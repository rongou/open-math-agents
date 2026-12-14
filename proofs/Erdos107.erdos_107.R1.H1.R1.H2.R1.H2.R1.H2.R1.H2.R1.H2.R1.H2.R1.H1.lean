import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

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
  h 8 10 11 = true ∧ h 4 7 10 = true →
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
  h 8 10 11 = true ∧ h 4 7 10 = true →
  ¬ (h 13 14 15 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p1 p2 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5
  by_cases c0 : g 13 14 15 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 c0
  exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 c0

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1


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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,false),(3021,false)],[(291,true)],[(2219,true)],[(1146,true)],[(3567,true)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x4013b09532180401390c432180401370b432180401350a432180401330943218040131064321804012f05432180400fe09875080400a609865080400fa09874080400a209864080400f6098720804007e09862080400f209871080400ff0c321080400fd0b321080400fb09321080400f908321080400f705321080400f504321080401803fb718100400fedb604000000af0403fb6c81003ac03f72d41003a403f72c410039c03b72d410039403b72c410038c0372e9c1003840372e941002fc0372e8c1002f40372e5c1002f8032ea501002f0032ea401002dc0372e0c1001e8036ea081001e0036ea001001d8032ea101001d0032ea081001c802ea1d81001f402a61c01001b802ea188100400e8760040000000f041d80261d9010029402ea54810019402ea1481001c00261d5010018402ea108101400da742040480369d00101000ca7440403802e9d08100c00ba7400402802a1d0c1001800261d10101e009874204010029d914100000027c100a754504006900c654504006700c654104006500865450400630076541040000008f0402ea0d8100c0098736040280261cd0101a00654370406001950cc101200dcb23040000001f040261c90100e00732120403001cc840100a004321204020010c840100600321060401000c840810000001fc1000006f040000005f04000013c1 (cond (Nat.blt j 2) 0x1243bc0203e001c59c0188800148840141d402a1d4c10031bf0021f9007908b02ea1da01007888dc3661da01007808d43261da01006f88cc2e61da01006f08c42a61da01005c43fb71601005bc3fb6d601005b43fb65601008e832ea5601005a43fb61601007e032ea1601005943fb59601008c82ea59601007c82ea19601006a07f4261d9601004f43fb71201004ec3fb65201004e43fb61201007a032ea1201004d43fb5d201006e43fa9d201006dc3f29d201006d432e9d201006f82ea192010031b00031ad0021b7005c4798261d9201007d42ea55201006d42ea15201004883fb70e01004803fb6ce01003f83fb64e01007ac32ea4e01003e83fb60e01006a43eea0e010069c32ea0e01006942ea18e01004ec6c0261d8e01006fc2ea54e01005fc2ea14e01004d026194e01006e42ea50e0100698261d0e01004b826190e01003903fb60a01005cc32ea0a01005c42ea18a010049c5f0261d8a01005b42ea14a010048826194a01005a42ea10a01005d0261d0a01003f026190a01003ec5c0261d8601005b8261d4601003d826194601005a8261d0601003c82619060100598261cc601003b82618c60100588261c8601003a826188601005b42e8c8601005ac364c8601005a4324c86010059c260c8601005942d8c86010058c258c860100584314c8601004fc2d4c8601004f4294c8601 0x1d76532904017cb7653290403a4dcb4329040132fe74329040130ed7432904012edc7432904012ceb7432904012adb743290401a5f7643290401a3e7643290401a1d7643290403761687654329040370edcba1904036eedcb71904036cdcba71904036adcb8719040122fda8719040120eda8719040171e7643190403661387654319040360edcb21904033edcb72190400f6ea872190400f4da872190400e9fe74219040336edcba09040334edcb709040332dcba7090400eafea87090400e8eda87090400baedb750904032e120d7654090400fee7653090400b6eb743090403280fa7654309040322edcb2090400baea872090400b8da872090400adfe742090400b4a8732090400ee76532090400a6e7432090402f4edcb1090402f2dcba1090400a2ed741090402f20e476541090400e2765310904007ab7431090400f576431090402e6dcb210904007ea872109040139f7621090400b6765210904006ff74210904006de74210904006bd742109040069b7421090400e376421090401e80fedca80401e60fedc980401e40fedb980401e20feda980401e00fedc880401be0fedb880401bc0feda8804026b0feba880402690fdba880402670fcba880401b40fedc780401b20fedb780401b00fedb680401ae0fed86804023d0cba8680401aa0fed768040283e40245a00207d40282f80)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x194ba82a04047d64ba82a04047b93ba82a04026e873a72b0404a4649872a0404a2549872a0404a0539872a04047e439872a0404ae654872b0404ac27e654732b0404a7b9d321a040234743b21b04023c872a71b0404a4276654721b040274653721b0402a9643721b04047b270657321a04047947c546321a040228741b20b040224743b10b04022c872a20b04027d641730b040472264654720b040279643720b040260651720b040275641720b0402a9631720b0401f4431720b040238653710b04026d643710b040234657320a040232657210a040267647210a0401e8437210a04043a546320a0401f4434edcb989040432edcba79040430edcb87904042eedcba6904042cedcb64904042adcb964904042cedb654904042adca6549040428fe86549040426da865490404241f6fe765490404221f4ed765490404201f2eb765490403fe1f0db765490403f8edcba390401b63f6dcb98390401aeeda87390403f61e8f7654390403f41e6e7654390403f21e4d7654390403f01e2b7654390403eaedcba290403e8edcb7290403e6dcba72904017efea872904017cfda872904017aeda87290403beedcb6290403e01b2e7654290403be1b0d7654290403b8edcb3290403b6dcba3290403b4dcb832904016cea8732904016ada873290401f1ed763290401a2f7653290401a0e76532904017e 0x1d9ea76a0403f8c9ea76a0403f6d8ea76a0403f4b8ea76a040564dbe876a0405e5cbad76b0405e3cb9d76b0400edca9d76b0405bfcb8d76b0405bdcbda86a0403e65bbcbda76a0403e4c9da76a0403e2b9da76a0405325b5cbd876a040530c9d876a04052eb9d876a0403bab9ca76a0405addcbe75b0403a176eba5a0403b3dcea75a0403b1d9ea75a0405a5cbad75b0405a3cbda85a0403abc9da75a040335c9d875a04057dcbd865a04057bdcbe74b04057dd65e74b040531dcea74a04052fd9ea74a040573cbad74b040571cb9d74b04056fcb8d74b04056dcb6d74b040077a96d74b040569cb5d74b04056bb65d74b040569a65d74b0404fd563cbda74a0404fbb6da74a0404f9c5da74a0404f795da74a0404f585da74a0402f2539cbd874a0402f0c5d874a0404ef86ca74a0404ed95ca74a0404eb85ca74a0402e895c874a0404f296ba84a0404f095ba84a0404ee52d65ba84a0404e196ba74a0404bf86ba74a0404bd95ba74a0404bb85ba74a0404b952365ba74a0402b696b874a0402b495b874a0402b24fd65b874a0404b14fb865a74b04008b9c02ad4e64f8659874a0404f2cb4d73b0404f4654ba3b0404b396ba83a0404b195ba83a0404af94ba83a0404ec654a73b0404b8549873a0404e8654873b0404e2cbad72b0404e4654d72b04026e743cb2b0404a195ba82a04047f) (cond (Nat.blt j 6) 0x401ef142e01d04d0a011ec7b90b900ad4364e500ca871043f2a56011803b61d414be4690be0b80702f10fca8680455b02bc2b436a5260fc8658054accd772190a415e67108801e72bd0f80fb96580402e595010b96518041a41bc8fbb61cca41ca8d76b052a47c96a02e550e01335a95d74b0401be2c3c82b95c4c9401bd4be4bc0fecb88043fb2e6012ba56a2fc6735640feca38043fb29a010feca88043fb2a601dca320904a9772a0ca41dca96390772a592410e709632080538c035d91412f82b807d57800ba76404cc42e994e010ba643804bef72990a415ac096421804f9c067fdcbfeab0405b1dbfedaa0405afcbfedaa0405adcbfed9a04067adceba9a040435cb9fe8b0405a7cbfed8a0405a542fc9fed8a0405a342fb9fed8a04042bc9fdb8a040429c9fea8a040429b9fca8a04062cdcfba8a04062a423c9fba8a040423cb9ed8b040661dcbea8b0403fddc9ea8b0403fddb9ea8b040620dceba8a0405fedbeba8a0405fc3f3d9eba8a0403f5635cb9da8b0405f83f1c9dba8a040631dcbfe7b0403e9da8fe7b040561cbfed7a04053fcafed7a04053dbafed7a04053bc8fed7a0403bdca9ed7b0403bdda8ed7b0403bbca8ed7b0405ffdcbea7b0403b7da8e87b0405fbcb8da7b04052dcbfed6a0405f7dcbe76b040420dcea76a0403fedbea76a0403fccbea76a0403fa 0x107ca54d72b054fc8a86d74b052d57ac05fa2ec46c095310804c94073f63a636464db9543906e535cec1095421804035cc9c12bc0a13b42e45f0095410807b5cc4241004310004026c36212b0fd17d0a80a90b9652804b94ebc466b63147f36f27b2790b95218054c41d95b01b8af92c01eea575cac1013d49a099ccf85e4f4029049c036a1cc13e93bb1ee1ea343f2d02010fcb428043f2d0e0100b64020402d9088100b54300402d90c8100b9432040190c84100b953204a953ed8721905288bd8a34c008ec8e8ebc6f8cc45b002e594810fcb65804780eedb0b96508043dcea002d90d8100b94360579920fcb5380402e54c01291e86f76a58ca41682e590a010b9631804262f2e92773eb00ec91b82e5086010d0950fcaf4a9c150c4201016c49d5e56ba94d72b04033f271629102d90860126c44ea190e1cac13549003ee460421870b076a39d2c157600390a1b046b34ce56ecdbc8253b002244640fecb48043fb2d6010671b33200e15b00651d1a003b69d413353212f70087320044c5c0b9653804a3a13731aa1d6d4da594e1cac1da8e76b0539001fc1b73ce2f212d5d8642849d9a1cdf823701a7007ed76d60a0246902e590e0100b5434042d50c201656b8a814c3b61c824123d017d96f16d08907e02e55060100d7325049a05011dc035d09413f63660b54108057c4997b5c84241))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x405ad5a35a6573217d15ff2ebb5ec100d874205de53a50e44d43fc261502011af56a2f12cd0792efcb8ed7b042b401d084415364b66f693b872a0402fa5a757c5a05703f40fcb768055ad4f54ec2b832e5960100cb9760403f2e5010fcb918043f2e4e010fcb948043f2e560122f360069538259d8d98c426098541807b69c82413fe2cd007420104b80bb02550820162a33a364eda7329061529cec195ba73a041c81dcdec057706153052e2275627b3eda721907725cc64100a872305e859d55b9da86a06e76a1281b9da85a04b858804db9532906e575cec16e00730f30158d4ccedc7c14954ac02594c4167a672853a72b0594e9cac1098530806e769968136eeda632907b69c424194ba63a059ed0ed0b524de854a72b05306823d842a71b064ee10a816b04ee4f4da6e74b042e990a01014d7b6a0ca412bc2ba67466c0fc9538050cd0972575d2c1248f6a175d2c15e91402194c8100b653204bdc1e5d2380a693b542a05a9803f50ae0af572014fcaa54b1bf13f0e806e53b93d0d30a77b6aa6a86a442c3feda953290426150e01b85d74b04c2364c3f2e16010954308043d8bec6e90fe4ee18a810a756b3b6a1886415e5436210a0405362a05a06f300da95504036a594100da98504dd06b4b4203f200d754506e575d2c122b1eb0095434042550c6010eb0ba5438058cc44a90aa 0x42e059438cf981b43976bf9da810eb4f100df87fcdedae829cb84f5934f020bd6e761968106a3e31621a7d87ea2b04fc90b3fa8842410cb531804914a007e9cac03b69cc177672e250353ab61b9d2c1b5d863a0618e9cac10a600da72505093b688424109631080618e886c1009a86e74b0478d69c066e36b6aa00e7645051853ad2dc03fa9d416ae76ab86d74b0568c32e196011becbfea8a07aa190a41017d0f7478059d0f49d9c72d0c5afb6a192414e46a8017c8d94d16569cad2e4bc91e5ba59818b04f46dc57b243943522a1e406e4c316876313e1761b9a64d72b0530d5006d062f2cbfda6a0405ee3616282458567274b52ee475060950dd3bc873f739098210804e982dbb6a086411610cb6538049bc8e502d2c0dd8ae425484201b3d652a0594a1c6c10179cce91b9884e90f7206351323a200da875044e52b5af50bc8c04c85a83a42f851b81b426a2bc00fe875044e84a8c13bd94e72b05bb6d7650e8100cd5ae5e0cb953806e5b5d2c13791a76e9b64d72b06d7590e810cb6438048af2ff9da81d64e72b07f9c84241010b10c0cf04c17cc05b35ad76463d5ec5a70cb974804ff1a90e936e5cca417e36b7a83d72b0440980a137c4aa139728036a150e410786ec47a00c95684fdd9857f97e168c7b07c10ad1c46d1badc8c3f25960147e4a453e96cb74a059945df6a190a41) (cond (Nat.blt j 10) 0x163a2ad0f732b1ee5620a47305701671681293eb72a73c0065321054df6e18ca4176e12e7c3f769c842414794631be019b1fa9ec17f83fc40fa210f871fb00fa59d99acaa03c8c998d4490f99d8d18c3f402a1ccc17361e84be2f725fa1eb9e917f13b0fd8fd0261486010cb9548044ac48c3ec3a43d91b11890e83dc4b07de56e98e81b85d72b05df832e15201125264064c4d853a041936179cac10b500f8198999d8b09fc3a4bf47812d8bbc3ecef41a4c8d5894d04e44e82b81cdd30b50a7be7765fe1e8098421806d76a12811deb9d890983bc7bd44e10e9cac1b84d72b053b5d843a0432e10e0123b6f6139cac16c2b406657324320ec0f25e8183a53990c08e46ac1bd198573a00edd9909d83803c8b0064323040190c9415372f26213b272f42f0e92f8217cc70ef4e30d7943988d90b41b06a21ae9ce81462736005e06f50ac6982d50c601460b5d864a05ccfb618ca4100ebd8c54c44a17ec9b82e0bb06bd48ddfcfd43801f04d03b04fc3e006303ae63b26d0b70e9a86432905ded4bc4997e4ba86b5485e9519c39439d90e9cac13f43f20cb9438041e2e769928112f0e71260f30ec43e00954240432e14e010ef06c2292614a9c6c126cf614a814f8d85e74b0403a42630ad0bf5f02e1346913e01c973a16e02e76e61f60964308042590c60100964340576088b2ff6a28120343c 0x117d0c5ec1943ff6e79dac10118c6807c47d93e806eb6f56f65eb1e232a07909fb468c1d4a150f006ec6ea6f04686ef5ea1e106d3296c3f6e0e010fdb848043f6e16010fdb86804bac18bc062e10dc18af0fc974804583b6e9c241edba71907b6e9ca41dbaed7b050f3725cca414b00a25b277a063e02610c201c96d74b05fa8914ac21929cac177d5b9643a70b04885ba64a040670421a70b076eb9d2c183ba42a0406b62f54c183257e47a177176dbae76b0468c5de0ee98a81c9da65a054d884281eda62190406ba6e142e00cb985044d9d2ee31961dbd40e4250a83f8500db96507b6e592411664f7edb6429043b49f88b488c182801ad50a5476b4038109995418ed2ea203f6e56010fdb9380420609418210e822a465203a4901ac9099ab51768342f508c032e1901576e3b5ec1db8ea7b04f2e400edba507a9c8424123215eec89032594e010e3c9da86a04fa87e2a135cac1060019fda8401d0c84100a732504673dedb8649042c4fdd9d95f05cfb6e1524117417f12f3e2cbafe7b05c56a7f6e39d2c101a886edb8729055cc7b76e39dac10cb86480403f267e6746796bd6fa6ab66a66863c6360f20ac63e2b10fb32f12d1f23ef76c76046c1262818356e36b30cb8748042a0857356516a16b0a706a765733106d1fbc662f7734c2129222556600774468db87209047891f406703ee)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x1322062f9cb98c18f08cee171d2c100b8750043fadd60100edb7704e3af660062a87f58a9d060e87b8032e1d4166b1be110e96acfa9bf5d7818f8061bc62c1a889994edcac12240b5c9fdb6a0401bf0accb8fe7b0419d694017d061a98c8dc4622147995b864a052807fc03254d012a606d1b9060e82dc7e588210a9c2c1482d90820117d0723e301cb52ac891d6c60ad00a8545047cc7b129c8e9f987d1a987d418a419b88712601cadcb52a42e17f50060b42b8021cc9416ea060063ad5f8eddbc10458a8884da429d28dd30ee494a195b873a0590618573fa1bf142a7276a16814a31ef1e87e22365f06a2702806b018a00c9320805af727614e81120018c47e4187706585efc5987a8bd53b50a88cc9f190a9c6c1061f24ed90a811ae07b13f5cd995d4047747b54e841e561af16d5745fe1334e62f21bb061f8d949e4bd192e1ca81eda6429045bc4f4047d0ac3aa6bf33e07c1a627f33c2321f32fc060dc5989cd7bf6db9d2c101ca11ec58cee0ce869007276e26bc480372e04100edb85057e9cbc6c82911ccd379148f58c3fa9c86414343ec3200fc54380403f25501011d1fa8cd41cd6a0ccc5f42817d801d88441081d474704e97af011c8032595010c962180432550e01edb96290519c19c06f16fa46d07932e06c5a132c1764644680fdb65804db4698d5ee0713a706e1a0 0x17a615d99dd03953e42e509448dad9a998a07e419f10649018e63e312422d062a15e02e88d03f6e52010fc4f64f40bf0c9541804ac82ac4b91dd5ba52e1ce8133f01481e89eb1dc03853d42d5085fe57817f08a4506781a89893b6d90e41063fc2d4ff03fc3e032d90601062895c93bc8b8ac2152e8ec15a90b912f6f112d3b0013f1db02f56f08953a41920065f03fadd2010664f00b00fa0649018e166f093b03d07a0285323362f061fc04fa3fb0ac2762a10aa143e88c818f44334354ad0fdc938047aa4f2d8a81277edb621904077b1fb56e2a636a62e0ed3f31e701dddfd0ed07897765062bca5b74e667726e53ba72a064ee9ca810fdb5380418ec1032d50e0143846200e7545048e5ca0a80054ba72a076d79d2c127d72501db9f95eb5da02ac2b48b93a48c018286b8653a70b042e432e9960101dc0b66b739063e90063c89bc9064803f7256010e14a995ca84a052e3b729ca4112a5a8009843404182b95cba3a04187200a832107b6e8ca4101385d95dc830e63a01ea72d00dc98504dd41e188819230685a45a6681841b59e004bf761768661238063a018e137e3241e872f063c0632772b0638ddd9ccdc858d41dc7209298cd74640663b80618c7dc5525061cc03150d01c5da84a0448656e10e810b51eb072316c0073d7644bb7276fd0730639018bd37a32072b063b00372a0c1) (cond (Nat.blt j 14) 0x13740fd060b8eec1944b55c4f94b863a0418e41256281f245ff5058c82815e1c54d73b043150420101589fbc19a5789f018e6068a568819fe063c1a8802e1cc010fdb7380403b6dd4163546e065f0ff89a02841dd88c18f906b53b872a049ac4e01b43d06edaf0053d7ea649dc18e1068983f6dd601edb731904193f0a50a63fa26409abc701f9def16274062f81a2157a067d818e81607aa1390648018fc63e56656856a1280f01f10716059d59252e9ce812a10f53e00f85fb854b73b043f255201832a70b05de08e44997d09f00443b41b4196c06112f01f85ed94d0ab418fa409b9e904cc193d065d5094f62a6a87f54630d7d17d88f54a4e52500cb952042d01b17dc3ac07bf7b47a21312ab35fcc18f84236a6628389b018b6067e55c819ee06380a8419367a006584b7740aa0ea4b72854635380639025fe30a8c6003f6d8e010e563b842a053e8401eed4b8a268064c9df0193d1cbd42c838c07ba52d2499c18b1067d15b419e9062eddf44b09f08d81f031265354f60a0eda84290418b8277014ac8d3b6e552410e02395fe13301ed818ef76b0e17791283fa064e0192d77700ecba7042817f842624fd0bd0ac439093e44848dc2f81e17f007b47a97771263f85fd4382a0eda854905f9d0d418ec67a1ee08980ab029018e001ec9dd449060818eb0671ed639236063d40524 0x4196100a83250402a1c9c1063df176a0e8195da83a056dc1866061a81f47a99c56f419755f72255e928187600a86250419347e02019227ec1f00c94218043650860100a84250767aa1281ea8f76b04ffb276a12810e1008061b95d15d88e08f90e801cb573068e568cdf89dc36590e010c964380592e9ca81d9ea86a04690fd82edee0fdfaa3dd2c1765063c4dec00d680aa400819ba00343d0027e900182930e57c3419bd066eccd849463f33b26ae4612710648019625e46f00ca94df98f13fcfdcbc81833065e81930c5d943a04dd09bc994db400609ca30b066e4fc4443f26f06581bb0dd55959b8df818616ac068f819bb1233343b06707264ab0c1978065c08ed780bc08f099c8f56c91dd1d48f818a04f5260c3d652a04006094a2019b73ef00fdba5050f09b0193d6e937253e066e0480cc4eb59b52a1589aa59acdec183e5e1061c8dbc18fb37026b3270b5421804fab6a39cac153e0a95b126200db650049956e81837471064a099c182bc5d643a0400819a1003065dc008197b001978065cc19717bd08197c36c17e06801ef85b422636c07bd085440061a402e9d48173300dba750407f65694282720652a3063b41a305a90689418f76a924a2c26bd2007f50642a2063b01a2f5a80689018f66a8209298f91f419ab16e7b8068cc1968064b8192c064a8de59b15e2592dcec1)))) (cond (Nat.blt j 23) (cond (Nat.blt j 19) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x418f35257729281da4eb2b0690f2cac11c00e306bec1c690edcac107607295ca43a0657190e8100ecb7305fc1d066d834f33240604ed2018eb95da43a0400b0062d43f7196010fdca980771b9d2c1edca429041862189b000ad062c018774e200feb7504372196012fb779da4e72b055fc02a1084186cb42a04999086dc2c10018a40b2062a429819a606ba419bc7ae9c842412276e30638818f20699818e817a06af419af06f13f00853200419e606789c918b8cd58b0cc04dc182667c1ee098410804aad381f95ca73a06572d8e8113a95c863a0402d8c941dc8e76b04372152013298edcac185cb72a0657298e817b6dcae76b05886dc2c10fdca8806129886814b52e6ba3e72b0769b9cac14ad95da63a0418aa001cbadc8424100b72130403ae9d41daeb76a0772badec17f74a60dca6580418b5a63cb2b0653698e81001981d41872062b0196906ab04f818be7de8c19390649c70608c02dcc9411419aa6e85f217a0db954804be47a478c94b847895cb73a04372552010018c1841c0186d0659018b977e721ba0b05d8589d90edcac173c73a3642341745af95cb64a04036e5481061dc51bc00ea875054e92c11c100dc943806532dca81019060fc7e969418b184ba72a0652e9ca8128b00c9644077279dac10ed4293119cb1fb1f800186058183a601967065b41937069e84b01a6f 0x1165066a1a90032dd90100cb75404186b3701bd0ef4b01270688418eb43d1e054cb72a04ab037150e015f6004b45e019650d953080436550e015650054302059e01bc2f41875004a44a8192a2abeda4329041b21065e12d92c818271730e442b00db733043859959d4036dc9810b706d942e42ec1bd5801b4193e001927064a44983c01a3a068f01a2600a5431041a61427101a41c002dd0541062f1a00b721104b8418ed53c06807b064e81a81c400648448c3fc1a3e00a7431041a21081b3067a475063e4ee1cfd9a8ecc3e438819385a20f827d00192312c67c068801a3c7560ca4318041a6b00721010419610b606b85cf003ae9cc10afeba710905cf019690cba438042adfbe10e9c6c132d30ae0329086014fb6e90a41ba4e72b0437210e015333660dc9658046a8c98dbd3fb73faa2814e432900ea8650419b1ea6432905fb002e99101bafe76a0400fb0628c18a1062a48dbaebdd2c1066f94acab86e74b0468818f73fae2810018ee06b94032e9c0100cba77041aaa06384032a118166107a0787bc84cb72a04a94187b062877239d2c1066d9c86cb74a0404fd4bd063ec037254810018e50e27e03e407a06a95c89c8019e206c946dc1afa067b05f17fc28a572e0e8106117a95cba4a0402e0c8c100b63270477f006e06f95cb74a041bc68c1c41867feb21090418744f527a) (cond (Nat.blt j 18) 0x5c801a3f3ba7790d2bd2a41803908f04e4d061ed08438d5dc3f7ae190a410bb01f8c197d6fe00ba72304182c064a9ec038090fa5b90019a3066b019ae06698690036615c1066f419b943806280c8d3c41a7b610ca4100da846043690c601eba4329041b7c3f8379281b3d067cc19b7065dbae9cca4112feba720907fae9ca416f436b95a731a07adcc42417a33ac069dfae18ca4186cb73a042b037219201005c8197d1a1062bdfed598906085690c84bf21cae82c177e069c83658c601863ba2b045b436e196016ea001979065b1bb05f05b401d48441096521804bf81a6e4245ab57f1372ab1ff062f9addfd059e58ee8ac17610c96318052eddd800a9ed953290403b72541001968167065ac5a018662e91b20ac123953cb2b05ab1ad0183b062d418770f97617335a00e54b6065f8967a84a731a04fd80065945905c41964165065b8196806994fec18632e63ae6b27a32a2064f5689af837254e01067f1a942a17736edc87290402dd0d4167546a95dc84a04fc418e72f6201a3d843cb2b05cc6c82c1062b4013d064f0196100a432504183b1a75002614d81069c8f0699856796a10a0ca7210904bec1b39060bc2610c601a43b21b043b418e307f0a100193642d15dd82d019e6065d419303fd6b1464067c018f2ba4210904fda0e990a811e900ba645040066b819ad0638002e9d881 0x5300cb85004be41b3d0639d7d8ef0fe9cc8dc01aa500db852053841a21862ba1b0465b6101a6b00db932064f618a8126d6682e901aaf67aa16812e747f009903f72160193c862a045840067941b230dfc418f1872ba1b057acda001b10659c1a797af006dc799fe01afc067f41a720709c193e1b006aa81a78065d13e41962062d190ee8ac106d4bc2eb6321797260c95318045e45d419ef06426d5e91a1064a01b5f8801b41b8067806d81c24068b0183d72873046e66a00cb65404fd432d94601064e5eacee0276106bdc446b33723e06bad19c7fc5d86b019ec0019bc061ca1cee8ac15e233f006bc6cc1a2706d849a5c8dcad994fc41be106ffc18ec6fb10193e17032e5315266ab62306ba06a90f2dca8163295dc43a0419e70019b01ac1b0062b5c81988032d94814650688c18346f742f06ab95f93b4188406b912c1bedbac5bc19e50c3f898f73aa1a8132b063f4189edc01a96f5068855f58060e069069c01ac066b06a1bd10b15ed3a81aab062a5bf18f8fa91881a20061c5c092b8e99be1ba05b098019e25c0066cc69c6ac19b206aa918018a877e069a04067fdbedbcc1b390639018303a41a22617e21a072363d3e977c092c9ed818fa5d6e4cd8006cf12ae54ee8ac16e516923d066fd5e468c18340019a8066c1c8ddec1a650b306a9d0f50a018a506da9f9447e7065fc182f)) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x76bad96811e21780659e53694e8117fa53b70b046c91e436e9520154a621a046d000689019720698c1a7b4b25344b7536ba73109040068b01a22230067f1df4ad598419e263917a301c6006bb819b43ba401be343706af018ea3ad064881b6263d069b6536e0e81165062ee1932cec106bf03721d201141af77f73ad2f6873b72b061cf2cac1066ac196d7ef00b7203054b01826001a25067d5dd81af37f306ef0ea41a36069c9e9e5529cec1873b32b041fc18b3138954cb3b04006884895dd4aa98d849419b7067c5dc81ae33a906ee0e941b3b1002e1c8c10669018a006f4fb0b40b11350ae2ad0dc9518041d40222067d07d93ac1b38067b9dbc1aae062f0a9d8cc19b466f063801ae006698eb00214c841068c81a6a06a8c1af57b71710b24b44b34ba2a80985318044536421a053fccd46cc1ab11b23e40649468c39869a576992810019a90669419ab6e60bcba6e74b0589437214e0185cb74a06172d0a81064a459c01eb063b01872060a9373d53b401aec087881abc06aa819a6063e199571a427806c890d5ce42e53e18f49ecda00067a47a9d9c18eb060a41871494e8f06bad381ce9cf01a2e06a8c1b6506d841b3f7ad062c418af0628d0d1991ce162f90e04e314bdc6d041bf5bc26f30032e4c01ea86219051ad390182906a9cff1cd001e51f406099ce41aa006d8818ae661 0x403ae98c100eca67041a365c1bae069c1fc41b62068a10b8506ad41b3a068c8843627b190ca41065c41ca26f01a81b632c6b66a01b11a2001a747f2069f81aeb228201bb4065a9506eb002550d811a1068cc1a6d7ee06cfc1a2542b0085324041c3342006ac41ae10087426041f019ffa8421090418fa4ec1b666232707c1b05b1eba6429043be16990e810619007eb069e01a6d17b068b41ae40699dfa01b65061943cd0901ca72210638ce06ab01abc06bdc02610c0100a943104a523067e402e9c9410f1060f3ae884241061c53de10e886c10985108053e81bab5b80ec009432504187296cba4a040259088185a631a056908001828081ba66bd0639000609c6f8026e069941a6006c901a3a7bb06cb019f23f800a8521041b37060dc1c2047406be41a7e06ad8fc40294c8410649819242f13e967d068066b0193e3a006df8e0e41f24f17e84ec0db854804bc8182feba632907aebddac11ed2024ad67c16e1e36661e10099c03fb2d411e7b85e72b06132e8e8116e0fec848046f32179cac1008d019f41a70fdc948046f653298e81008fc1a3123e2332e4670067c5b5c193106dc41a2b7ac06bac18f96ac063f41afd0678cfa5f3e3069c01aa8067f59b19a01a7c94dc83a040372508183cb62a06532d8e81feb632904b06ca897fe1aa4ed4ec83ca72a04b806f13b4bd86ca0f2dca81) (cond (Nat.blt j 22) 0x41e01bef5bb00cba64041a7606dc01b2506de81c2413d47817f10db48a47e47dd965ca43a048ab72b9d2c1301a6a00183130306ca81aad060b81bab062ac4e4da0183d06fdc1c2113a4a606dcc99c19a91e11b909399bd14bc7c53888ac788006ac81abd060c01b29070804e41aac2c32e99201060b01ba9062a44dcd98183b06fd52901b713f506ecc6fc1b75468073ac1bbd36d06df41a63469072060071c939948c19a123f1e785cba3a047069904feba70904790fdc32e90a0100ae81d47903fb21601224c86e74b04006a90182506e899f1969086810651b5001aa806acc1aad069a01b6c06bfc1aa20608c1ba0062804b90fc1ce206ed0d901a41be006dd01a3a4605c1ae706bdc1b38071a403ae99416c1be7501bf506ea44b91a51b07063e53e41977722235ba6e72b042e4d8402a1884117260cf01ba906984197feb62109051901aa132d8a81b84e72b046bc6e4006ab1ffca8c1aa62a106bc1506f841af8381bef12846316a1a700eda770419721ae069801a7a7fb06de01878126437072e81bac061071852d41b3006d90846a06dc85b402e190c116d0b20639419fb068d50fc7e44eba4319045ec18dafd9a87c65b290e811f2009f01a3c06ed002990c011786bc3321ee224ca6d74b040069e4a981af6069f81ae8341bb906bc0606f9c4810ec8b41b7b22b065bc02dd51412ef 0x140c06ae1c9dcac1b2506ab08b1c8c75a40f7065d8aa43067b17c018211ae23257eda7eb2b052888c81be9062e46d18f06b86bc1a3b001af42f82ec38a72906aa82ac1c2272372506c8e576e0e8106b8c186406f8418e110021cc84122c066881a76062e9bfc9803a81ca9476070b01c2a0ee0e90e55f806f901be6063a83b21cec82c1068dc02e828672506a9829c1ae0061842070a81c26065b029402e706b9c1be725c801afe0a606ff41abf061801bbd062f41b3c26346995da73a059899cd9c4472306a901bfa0dcfdfa419e07aba5b643a0402e42ef0a306fe866fd06bec03b6e84172006a848841be306785796576e92810c8c01aba060ec1bb8062e0edc1cfa06fb1bde57720e8106e8c2c86f08b819fd23526a06f8c022a1a3067c802ed06ba01abf2eb06b88183b07e06fbc1ab7060e01bb5062d41b2c06cd01b6d163474073dc1be919bf0ff36ebf9ec13f9574064b81bbe42852e37130039d0941a83e72b0418644236ed06ff8d06bbd1f12b508b17610e8106de51e51fcff5ae9053400183606b881ae306cbc9b01ab2060cc1bb0062c04f81e41bf0071e53b51981b27069e0799136d061881bfc5bc066b820685700e3069981a458019625341fe6aa36f0e41f85f9138062b81b781351f61ef230001b3406af0adc1b2e26b06ac4183206ebc18af13d40db0186106fec19ad060))) (cond (Nat.blt j 27) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x106ecc1af7072a41a2b218958881be5067dc1c73065841ca306e897846a8706188f06aa41b68a72cb1b0763adda81061985a41be9862cb1b05894033506cc41b3206c8418a227f129701ca50689c46210728cee9d981ae7071bc193d073a12d41b7e5bf132872cb1b041a3a06a929cac42c10648c192b26306f94006cbcc981afe061fc1c6c64193a06dec25bc5ba3c183973f06cf4033106c8c1b28325601ca15018b706bf4187e06ef41c7f067aced9d881ae377e067bc1c6b064e41c7b06d881b72071c418e706394788d06188b94c06bbdcf81bab06cf003724c81060de5771d2815b05e25e13b65e3064c51c179bb71c4241862a71b0579c1c6f30593cb72a07fadc86412b22b314ad298b1c6c100ca4ca0bf50071dceb9ce81abb071cc1c75071e41bab26a068e49ca98adc2c12019ea93da62a0479978c032606be01afd2f806bc8187306ec8d071d019e03ab73706ae1dcc18bc1b72ba23b062e815084201070fc192d071bc1c71071d41b3606db81ba706eecaafae9c8641eba42190419eb5b65b526f23b3aa5b70984208041a32067e118d90adc2c1a62b71b046fc49419e273326537827c93ca62a04006be8bf85071b0e8dcbc1ab006ba8186b070e01926072c51f8032e0901068861cac86c100b8213041d2f52c001af62ee06bdc1af106b98186706f9018e4072b51e82b41c24 0x106c814987072b84b419ee071c019ae063844d83fb25201201bef14cc4d8ea179cac14ea73f5be2c4eb6ff9da8133276d9681001c31501b690639c1c2f063901c351a0069a41ce706bed484021d8841071a819a877977b52427685ba72a05fb13940441b71063841c3217d069981ce406be019e60669802150d41062d83fae160109388ca1fb5dd53c003663988ccb256e9ca810feb9480432548601b9ea85a050e0cd44b5cc800c1ba500b765504018da8dbc014dacd8c014d9c03b2e8c1003073a40081cea00d901b3633606f981bad06dd41b30062c41c7e06fc01ac1cb4072c81cb0072b8196c068d819fe3e962d77506bd9ec462ea061068b17dd7d97f4fad7e01802c1297ae9886410c816aeb642190488459c1a247752a73ba2be06400d841b3306cb4306ea818ae06fb41a01caf06dc81c7b065a5e5f35f50658c8e92895067e57d0fa03e41cf452a3e677206bcc1cb1068cd8a819fb072ac59c5d9cf89a899ae179d2c106888033f06cc4ccce066072bc18818e506cac18ac06fac1cad067e4f91dc01af17ac068c58a019fd071e41967072a41b7006bf5db1da01bb94075f25f15f893da72a064f29ca813e45f11635e0525064fd1fa172d92815705f3414981c7e93d852a05385dc74a04f3502e12e250b8d1001b2b33932d0600729cef9da81aeb762141c7906c9418a62a3766) (cond (Nat.blt j 26) 0x1001bb9071dc1e819ef064881a3706bac5072c419a1068f5f814f46e88f840698c7f432d942010669819e41fd0819291e53a6064e81caa6be066e003ac3bb06edc1c75078068d419ed064801caf7be53b1b800b7621041a601fa066907ed7b419a07e1063dc1bf11f8064e9ad9bf5ac019a2063ece98dbcea41be5001d8eb81bb5067ac18fe06ab42074a41d2706aac7881926061817b1cb01ae11f27bc53900ea4eb4eac1d41a32077bc7e419ea063d418fd06ce020708c1bef663060fc19385eb073b9cac1970720073884e0e9018f93f636d06f8ce8c182d528001d0192706c06cdc1ae5369068c41dee1f82c19e906493faa18a41a862109041c731be7b87ba06adc1aa7068ac19335bc2b5077c81ce706e8e1ae9ca816b416573500a72130548c19375375a906089fe01be6d63ea2b0403718d8196cb72a0429403724c010d96218041c280608c00719c1d6c06a37e3ad06dfc19819bf06aed800986220402618901072841c63071fc0258c80100983200418f6008632504021cc9c1071946c01db7069e419fb067e419250086435041cf60094320052adfc8ccc1b29254bca2003fae94136c7a77a90cb862804ccc59fae3ddac195cb62a041bbe0d9521804183dd9eb85a053bcb013070e01b7037d06dedb3a0070d818eb1a7067c9fac1aac071d01a70073b9886e82c194cb62a041c3a 0x1073908dc19f2065d1be003e63ea3e80b2341d3f0689c1932064e81a6f078b01b75236081c60070b1a80187c401975628074adda1cf41cff3e16eb064d90ccea81c203e0061a93bc00b10a906590c074f81b7406c88e981cee068981961072c87f41ae6069a01d2606184694e815e0a00d9634044061881838061a18f2dca81070be53718e81001be23f03e10a50ad064f47e41a6214ee1fcc8073a81d3a06dc01a2206990183d37c00d9534041ae1074846813d41cad06dcd5e41e26fea7329054f90981e8036e50815b6070a888000a1064f02a47d41a60101ce8074d81b6c067f8183937800965360403258d013a7064bc8a41abc073f05ec1c2f7af53a1aa4671000a607e3ba067ec192e0698dd341c2e7ae201e2022a1019361f206aec1a3d074e41cfb060d81b69539545e88a119a5ae9ca8194cb53a053a069ce9003b70a33bb7ab070ac1923064ac1c3106ff4186d0fea8680419655f806bb41cfb065f5ce1cb402590d81074c81cee3b1073994d14d98ee9ca8146c337001fcecc1bb407d3b7067d018ff0649c1a3c072d819a6119891b418f51f82740c192f220061a41e215f51c19e8066a088daf8196295c873a05c911a819a95333ae001ec1bb207d064c01cb40669198019f20ba7218051a818f21f5271068e41ca91e8066a41ab1068cc8801cf1064f65321ce8142d17e4be37b)) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x5e7d0ac1d2b6e1568065f0707c068fd9a819fd6ac065d1fed3075b5da82068dc19ff401ce9424627456a418e2636498d18dd8d40427070a90a90d9e075b16ac197369895de4193b068d1ae832d8c60164ba73a07b6d8ca41c5db64a040070941c2e0ed431422070990990941c28650cda981d256bb562065b9fd4d0759dd9169818e0062e818b87ab6b51cbb1562077484ba73a057d01a2ec5db84a07176192810748003f6e141fd863290403fe0e742b3fc0708124203ff070a13073fdad418b4628062c81978075941a33629072dc19f1062e9e95a814f019687ef1c1d6173e00cb966077258ca41068a419f10c531080589c1cba628ed864290717618e81001c220e14253fa3f93f8073e5abd4d81af7074dc4062d018ae062b1dfc1972067ec1cef067bdecdaa419a343d00954020432e50201001bff0be4223f6241972101cf66ac5330659c19e6262261067b032d5060154ba73a05a9130638c18ab46f66d065f9fe41ab2001bfc3f33fe1c63ff0bb20fc01cf36a9530064f019640678d7e01872063881924062a88fd1b90b4fb032590601067a019250679819fa070a43150c601067bc187206bbc197bedba209041d2806d9b13658e814272a300506eb00101c20003070cc0081c6d001bf20b306c901a70068a0e075802073a819ba55eec1a767f9715d81963277073807fcf8019e0 0x1133728404d41dac07656dd8fe76a05ccdb958c18c40475471066071c84f52852812882a419c1b72077c01c20569068801d3e070918a81af45a6067f90b81eac075f81dacc4da83a041db1cba7219057ddb886df60f9cac162d62c217eb6ffaa2811403618d4195b863a052941da4c4d953a042b4ab01cb601f781fc2841b6a077a01bf8561067e01caf067d81da4c9d865a0474e66730698c0711dc4cdd46a07d07f06da01de65ef6bacba73290419f106bac1c637f6067dc02e9c9c106e981bf453d07a801d72067c819f4063cc1da0c4db83a04bdd6c923f4075a56cf61b9cac14e1c4d863a041a3d863b72b040071b81c6b4640719c19bf5449118d1c04b04ad60718d1bc1c6607600ed9850559c1d22073b01cad071f41c38061841c790db874804036e088100da82204036e0c8100da842049e0036a148100da862055d5ad019b457ac9db76a0418f1073c81e70478edb720905b981d6306aac98a0ee9ca814f200b83210568018e206dd41b3b5bc06bc5f916898869c2c157b6a67e1074e36cf9cac157600b8621041824db6e72b055d41cf10cbe97cc1d75066ce5536cec10e7478001c2f06cfd90e9c6c1725574002079c80070dc1c2c0f643a074b819fe6e46ba56b065f42533071a49a40070d818019a96c1d2d6e30c1b7d7b3fea72090418e9060c5a940428070b01c340f343742c) (cond (Nat.blt j 30) 0x14bc0f2060e01b2e0659c18c1dfe06eb1ec57a1ea56cd8e9e85de81a357e86b077c075d01ba277b06ba98a046ba06fd1ad1e91e941c76078b9bf066b2006901a374bc072e43b85fd2ec3c4183706cb41966062077f41bab7b057a077ac65e77a85b26397a0779068d1f9c0315090177a075c81ba077906ba189bf69c42416b706fc5ac5e85e881c73078ac31484201c3d852a05ab40072fd2d539138c5fc1cb4068c9db1d575077981a786ff075a96f41ee3077e01ba6066cc1b2806585c7ab5e400c9546056f41a75fdb9549041a2195ba64a04315086010c54208040315088106fb81bb46356a1070900325098100c6426065529c6c1075aeeb1506814e66b2841a70b045070f4d661075cc1c3ba85f74b041d740c965280727ea1a810688400bd4b3077e4318842010c92108070f6e4a81c3d862a04afc392b841a058a000b4067f7276e1a813305fd7ff001ca800a8703054861c2c15e313c95ba42a040071e42bc2b91f11e9dc15b94ed5c94e96a41dab067801a3d6e4011dd2981b058c2b42bc1b52a01b7806bf01afa077d81db2071d16b01c260609d5bc1a28068981a24075910d01c2a15058f1394f5fa721090656e1ca81069c36e3e9ec1326327012891cc1c740684a40a94770690ab0c1b74077c81c2256b068881d60070998b01af65a8068810c01eae076801dae063ed7c97e1f 0x10040c3c94afb6dc86410041be1300e400408c940101e67004069d9dcc0101d210b90040b6003063d80094897ec04f55211bd129128069c53d06f83a13c84ac1f087a900a7215058c419e30689419ab068f58896cc3150c20176c4ec068981a600788c1b23074a9cf0029c40c106ad01c70071f81c2607991fb418f7962ba1b07fa9c4241c3d962a04197000488484207b9019bd067fc1d3d6400bf073d93b53b84804853a86d93e83801cf0074078bde8c1cdab59bc186906ef419ea301e67077f48cc9141d7d7a466b008643107176e4e8112e4e4077cc1a3493ba42a041c2866f63073a6a86ae001cf24e90bb1b24e60fd4f64f766b070078ac186506ee419e6201e6377f06f6a9077e48bc5077ddbb81aa507c841df36f10f0119b81a320b2133c5db83a07176d8e816f617b002e41ce906d078a01bb47366ec6aa076d9a901ca0013886b93c82e01ce806c0789e5ae90e8196ba73a04e9c1c216686297336a16a7001ceb4e24e11ab4ef07380806907890183e06ec819bf06cd0196d77806a91cac700c9542043254c201329068b4e06ff81be46656b106eb81d7e6e60c1daa075e01d236222ee081881c70676003d41e310dd012fc3c41a3a068dc183d63c63b001d75074818a86f401a5068e12f41cba0ef1a0)))))

theorem ok : empty (outer blk 31 700 32 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 31 700 32 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1146 : CC8.value h 1146 = h 4 7 10 := CC8.value_turn h 4 7 10
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2219 : CC8.value h 2219 = h 8 10 11 := CC8.value_turn h 8 10 11
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v2219]
      cases h 8 10 11 <;> cases h 4 7 10 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1146]
      cases h 8 10 11 <;> cases h 4 7 10 <;> decide
    · revert c5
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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,false),(3021,false)],[(291,true)],[(2219,true)],[(1146,true)],[(3567,false)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x403b72481004e80372e5c1004e00372e541004d80372e4c1004dc032ea481004d4032ea401004c00372e1c1004b80372e0c1001e4036ea101001dc036ea081001d4036ea001001cc032ea101001c4032ea0810048003fb5d41004800372ddc1003f80372dd41003f00372dcc10019c02ea1d81002f402a61c01003d80372d941003d00372d8c101f00ba8660407402ea190101b00ba8620402402e5d90100800d87600401802e1d9010040ab0098764040000000f042a00261d881003840372d5410038802ea548100a00ba8540402002ea1481001f80261d501002dc0372d0c100000023c100ba846040500369d08101200da7400404002e9d10100e00ba7420403002e9d00100a00a874304006b0098744040069009874204010029d914100000027c100a75450400a100c654504007f00c654304007d00b654504007b00b654304007900b654104007700a654504007500965410400730086545040071007654104006b00dcb33040380261cd8100c00987340400690065437040067006543504006100dcb23040100261c98100000007c1009872404078019509c101c006542304068019504c101500732120404c01cc840101100632120403c014c850100d00432140402c010c848100900432100401c00c840810000002bc10c00000fc10000001fc1000006f040000005f04000013c1 0x401f50dba7480401f30cba7480401bc0ba86480400c7b800c7ac0087fc01a822f098764804026b0ba95480401b30ba85480402610edc93804023f0edc8380401ad0cba8380401ab0ba863804017a221098763804023d0ba95380401a50ba85380401fb098753804016f09865380402350ba943804017d0ba84380401f3098743804016709864380401770cba8280401750ba86280401641eb09876280401710ba85280401e7098752804013b098652804016b0ba84280401e1098742804013509864280401650cba8180401341bb098761804012f09865180401b7098741804012b09864180401b3098731804012709863180401af098721804012309862180401e70e932180401e509832180401e30a732180401e108732180401bf0b632180401bd09632180401bb0b532180401b909532180401b708532180401b506532180401b30b432180401b109432180401af08432180401ad06432180401ab05432180400e616d098760804016b09875080400bf098650804016709874080400bb09864080400b9098630804016109872080400b5098620804013d09871080401770b3210804017509321080401730632108040171053210804016f043210804016a00fedb504016800fedb304016800edcb104016400feda504016200feda304016200dcba704016000dcba504013e00dcba3040139) (cond (Nat.blt j 3) 0x403a5fedb7090403a3feda7090403a3dcba70904037ffed87090400e1fda87090401f637bfed76090400af379fed75090400b4377fed740904012ed7643090403790f57654309040371fedb20904036ffeda20904036dfed720904036ddcb72090400adfa872090400abda872090400a9a873209040363fedb109040361feda109040361dcba10904033dfed710904033ddcb71090400f2f76410904033d0b97654109040079a87310904006dd74310904006bb7431090400e8764310904032dfed210904006fa8721090400ab7652109040062f742109040060d7421090407add084241002e9d908424100bf83b72a60100bf03b72a201009a83f6ea201009a03b6ea201009983f2ea201009903b2ea2010098836ea1a010098032ea1a0100bb83b71da0100d0ba00c0ed00b16800a23400b07f00a9753040282f00243b40203d801c5940189800149840141dc02a1d4c10031ea002239007f48b02ea1da01007eca883a61da01007e4a803661da01007dc9f83261da01007d49f02e61da01007cc9e82a61da0100ac03b72560100ab83b721601007f03aea1601007e836ea1601007e032ea160100a983b71d60100a903b71960100aa02ea59601007c02ea19601006fc998261d9601009f03b725201009e83b721201007a036ea12010079832ea1201007e43b69d201007dc3b29d201 (cond (Nat.blt j 4) 0x1007cd2e7fb5d0e41012f48e7dd950e41012ec8df5d950e41012e48d71d950e41012dc8cedd950e41012bffb6e8a41012b7fb6dca41012affb69ca41012af72e9ca410129ffb61ca410129f72e1ca410079ff6a1ca410079772a1ca41011fffb690a41011ff72e90a41011effb610a41011ef72e10a41011dffb590a41011df72d90a41011e771950a41011df61950a41011d47c75d950a41011b7fb6cca41011b772e8ca41011af72e0ca410119ffb5cca410119f72dcca410069fea1cca41006976a1cca410089bf5d8ca41010ff72d4ca41006f7dd94ca41006ef5d94ca41006e6dd94ca41010d7fb50ca41005b7f9d0ca41005aff5d0ca41005a771d0ca410059fedd0ca41005976dd0ca410078bdd90ca41007835d90ca41006fb1d90ca41006f2dd90ca410109c68dd950ca4100ffffb6e864100ff7fb6dc64100feffb69c64100fef72e9c64100fdffb61c64100fdf72e1c641004dff6a1c64100fc7fb69064100fc772e1064100fbf72d9064100fb772d5064100fbc5afdd95064100fb45a79d95064100fac59f5d95064100fa45971d9506410058fdd94c64100586dd94c641003dff9d0c64100eeffb6c864100ee7fb68864100ee772e8864100ed7fb5c864100ed772dc8641003d7ea1c8641003cf6a1c864100eb7fb58864100eaffb50864100ebc4add950864100e9ffb6e8241 0x1017cd9531cac1017c5952e8ac1014e152ea0a81014da4eea0a81014d18eea0a81014c90eea0a810179d9529cac100c8e1ce9cac1016919261ca81016895261ca81016814e61ca81015f90e61ca81013c952618a81013c1ce618a81013b94e618a81016d59521cac1016cccbd951ccac1016b72eb6c6c1016af2eb5c6c100ca5d97486c100afdd0f486c100af5d0ec86c10169d9529c6c1016959521c6c10168cbfd951c86c100bf594dc86c100cc990dc86c1015e8be595cc8681015e0cb551cc8681015e551908681015d15dd518c868100aa5d0ec42c100aa1d0ac42c100abe1ca882c1014c08661c281015b4ba5951c82c100b9d94dc82c100bf190dc82c100b8d945c82c100be1905c82c100c918c5c82c1009d50c5c82c1009d1085c82c100ae594dc42c100bb990dc42c100bb1909c42c100acd95c842810098d4dc842810099d0dc84281009dd4affb6e6241009d7fb2e62410149ffb6e9e410149ff72e9e410148ffb6e1e4100995487fb6a1e410098ffb2a1e41013f7fb6e1241013effb6d9241013ef72e59241013e772e19241013ed3df72d95241013e772995241013df6a195241013d49c7f9d95241013cc9bff5d95241013c49b76dd95241013a7fb6e8e410139ffb69ce410139f72e9ce410138ffb61ce410138f72e1ce410138772e58e41012f7fb6d4e41012effb6d0e41))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x10118b2761d68101c8b2f6d968101c832f69968101bfb2f619681019a51f1daea168101be3b6fdd2c101bdbb6bdd2c101bd3b63dd2c101be11d1d97b52c101bda9979d2c101bc32eb5d2c101bbb2e35d2c101bb32db5d2c1002b6a5b5d2c101ba32d75d2c101bab1975d2c101ba2d975d2c101b9a9975d2c101b921975d2c101afb2d7592c1018fb2769d281018f31b69d281018eadb69d281018e25b69d281018da1b69d281018d2d769d281018ca1769d281018c1ac99769d28101ab32f69928101aba1971d2c101ab1972dd281018a2e329d2810189a5b29d281018925729d2810188a1729d28101881a899729d28100ef65b21d281019fa196e92c1019f2196dd2c10178e5aea12810178656ea1281016fd9d996ea1281017ca5ae9d281017c21ae9d281017ba56e9d281017b216e9d281017a99b196e9d28100e9e5ae1d28100e9656e1d28100e8d99996e1d281017899921969d2c10023ba00df98899859661d281018ef2e35cec1018e72db5cec1018df2d75cec1018d72d35cec100dadd3698e8100ec5d972cec1018cd9531cec1018c5952e8ec1018bd952dcec1015da56ea0e81015d252ea0e81018a59529cec1017a15261ce81018959521cec100d86a1fb4ac100cd5d0f6cac1017ef2db68ac1017e72eb5cac1017df2e35cac1017d72db5cac1017cf2d35cac1017c72cf5cac1 (cond (Nat.blt j 7) 0x1670016fc7b01dca4ac3720a567f0fca86804190fdcffccd43ee596015fb5f3b96c74b076a190a413ea29ad53f801e65ba0feca68043fb2a60132ddca9649042bc035d91413696763f75f432772e0ba6538042e990e013e3dca642905ab4259086014f501fe3b6ff6ac101583b27f62c101583ae7f62c101fcbb6fea2c1014e1fc3b67ea2c1014eae7fb2281014cba7f72281014d327fae281014bba7f6e281014b3a7f2e281014aba7f6a281014bae7f2a28101cbdf83b7eea28101cb7b3eea28101cad48ba7eea2810149b2e7b62c10148b27b6e2810148327b6a28101482e7b2a28101c853f327aea281013f1ecb2e76a2c101bf53e3276ea28101bed3eaa72ea281013bbaa3f5ec1013b32a3f5ec101e9bb6bedec101e93b6fe9ec10139b2a3b5ec101e8b2eb6dec101e832e369ec101df3b6fddac101debb6bddac101de3b67ddac101ddbb63ddac101ddb2eb5dac101dd32e75dac1004d72a75dac101dc32e35dac101dbb2f6a1a8101db32f6dda81013fddab2f69da81013f72769da81013eee769da81013e72369da81013dee369da81019f9d832f61da81019f2e761da81019eae721da81012e9dbfad681012e1dbf2d681012d9dbfa5681013a1ccbb7e9d6810139bb3e9d68101cc32eb5d6c101cbb2e75d6c101cb32f6a1681012f9cab2f69d681012f32769d681012eae769d681 0x1843a72b043f2d0e0100b84300406665f36aa0086421050d18b99880369d90100da86404036a1c4100da843050914b08e4bf190a1c2c109542080405eb26c26d0f80ee00da87304e990814a003b61d41cbeda9a05cad4b94a8036a59411bc5371320b96418042e590a01a96d72b041e02e58860110036a18416795fe621870b041ddcc0000ed865044990952cc59958c7802d504201008fc3fb2ce010fecb48043fb2de010fecb88043fb2e6010fecb5805de03901cc1a585c3c9607006106a0a62fd4334723b5da81151c89d09c9b8d7c82e550601b4c863a04c836a18ca4101774b43206158ad0ad97b82e54c2010b95318046095b15a19d5e01be14d884281b3c862a076a188641018536421a06d721928106401688d6bd6f76ad0c5fcf2e0560414e04185017f168419cebd0acaf5af1bd9ab14fd4dc02d50d01098421804cc84ed2b04cb5c843a0405f70af0ed36614188ea9099addbc50e14e98d4199d002b938ca0ec0088802594d0162a4da887f83a8ff6e72a1a810b301a88c4c05766b1202610c601b5ca84a076a10ca41007e8b2be3002e595014bd3ed16e2211ff6a467c4330b95438042d50c60111ae0b2774e55b10b542180498aa1b5d2c16bc63852f013a1280bd0ad02d4c420100eb05196b001f1182e880b96518042e594e010682b33a90a8ca8d76b04f896a07d194e1cac1)) (cond (Nat.blt j 9) 0x60ee9ca815b9621a70b05fb54e190e9cac109854380616e9928101bad9ad9c9fad92f77237377637b363e00cba650403f2d88106107e00ba7600418bf00b86500402e1948100ba65204ba43f2dda0100b85470403ee19415ab5334a346707300feb860594a9c2c165a710a05969c8681653a72b04c916c03fa196010985208057a15c95c1edddf48dd90edcac1843b72b0616e90a816f80eb421a70b061bb6d281b43d71b0596d0868106d32d00b89898183167c0edb8680419491b02819c18a92bc2b62ac47743b0695234737a2062dcbf56956bdce9dd08c08dae0f5cac10690fcb538041a996e10e81068767096531804c9d4ee10a8153b421a0610a9c6c100ae418287490fcb64805e06280acca8d3f91b8181df5de55f16d969889c8b6a135c6c1a84d72b043f2d4a0152b841a0596e10a81096521804062f3eb066359ad9fdff8194e3c557522e22222c402d9086010ef4644f40639439190e1c6c173495b643a0402ad6e46a062225ff110610fcb9380432e59601cbed76a05200d76250439ca80035d08410ea5385becb6ed4b05dc24ed90a81018fd9cd90fcb958057a071733becbeda6a04fcbed86a047fd1b3619086415650954218072ebb5ec127001fb43f2e1a016375e10fcb628043f2d960100b6421049d49bc9950c0fd32e3b5ec142b73a6f62b546d56772c27b2e3 (cond (Nat.blt j 10) 0x17ae0cb94380610f5cac1b9ed84a0406612ee27a063a9ec9dadcdc9b0be92dc3f03ed4c53d58e4be0183e3b91bc66b060c06c590e1cac1061a46f04ea9935cac10ba6218043ad0861c2c16ada6d842a04afc077876a3776eb26a27412d00eda75043b47dc035d8d411b34fb4e30eb00d743104182757a5a82bd0ee7a50b64318072ff9da8100b96430402e190c14265ee062ec032e19011af605cbea86a047ff2ffa9a812b81ac56f060e9a8d9ec6be993b4ac101cf93c5ff95fddf06a4da0691dd02f15b5a84183800183b6ae0fe0e70a93677730710c3843b13c15b0cedfbc02550d0101b99ae48ec3f0395ab18b056365ee060a50f109802a1c8c10985408053e13d8ce4cdc19825504201391845c5ec807206bd6b53617ad4285383687e36a862422b6282b50f80cb9748052a402dd94410fcb758054dc02e5ccc1064d1ee48cdda43f2e52010bc00da72304e9a18e9cac1603f2e120122994b863a0487e87e00701d5d54ec32d50e017c9e49dc7fc7ef2fb61681cbeda8a0614f5cac1a85d74b05cec095b863a05ee59e0aa48e41d818c02e14c8154b863a054ee18a8153b642a0614e9cac153ba72a06a1b5cac1864a72b043b6a16015e573c95b864a047ae18a9c2c1342550c20143b620a04ae02c4067766a00b8646049d002e1904100b8623043f2e0e010fcb85805cc9dda0ee98a81 0x53c5ea5cf5cec9f3fb2dca410985108041fc96b995cba4a04d976e90ca4116685a431a052d0076a7ad76676f769064e8ac1cccf5374115e727c0af0b206794186a061d909402a0c8c13e148ee42a85e418b16876b60f406c00dba6104ad8ac1cd49d3b2fddac11650fec95805aee572e8e81ba3d72b04076373f7687a673e7623ea53024aec1927062dc290183ddc72109047256fc9d029c2a819bd06188186e3fd2818f47252b82bc7fa13c0be33a3d7cdbfd7bc03f69d411e222a16223f35cb86bc3fa59601ba4c72b04d3a5bb2928140073d7a07397b773873c0074321054a402dd94c100cb764056dc1fc28819b5060e8fd402a0c9413b100cba7104ea018b0721062e803dd91412e15f06f200eb951044c06dccb802a1084100d7433057957844d5c846895b55e7b2bf5ec116395ba43a0657b292810984308077290c24101a8d8ed2c51cc1c4072c060e418a12b106b7983b17fd4785a800d87330419a9060b00214c8813b6060c4a940369ccc1063b13f59d4c1bd17da85d73b05fcc186f7626eacbae76b046a475333e92742300cb954804f8a56e9ce8195ba63a06a0f5cac153d67963a720a0400604cd00da86504e95fc51b15f19b06d1ee69935cec13ab060985cdfe0036a18c12a3060e5e5b895ba64a049a83fae56012250d9c98a9289198150c4201000361c8c10ec425)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x14717e900cb962043ae596016c19744304284edc96d74b059e1e913ec8fd7b042d099c6f8ad0bd03fad9601a84c72b06dbb21281061df7210ca4100d9418fb2ad1cd00cb961059c4ee0b062ebf5c842411032590e013b84e3386d9c8dde43b76a3dd2c10628c04624e7061bbb27ddac1a96432904f0e600c964405de8182e5b6a3ddac1a94d72b04701ec9f850f018f033a2a200fd8750599803b2614107963572f6e7fec8729057cadb21ce81ecfda9a0418b7da9632904ea82e58c6010b96438054cd3dc2cc07a50648418e7006432505db59940190c8c1666064d418b70ea244dc1fc6a4195bd82d83f72575d2c10ac1fd7bf0652f60628803fae9412b1ea8f76b0427236bb52d4f10ad01e988a018ef4b26fc0af179b94d72b0727aa12810c942180407a82fd065cc18f72b52c032e550114032e54010c183963a2e76c870ab56e0ba43884b12b2e76992810a801e91fe4ac43b2e56011a20af6e93762f42f8065b82d82dc3b9af56d402a1c0c10f94f61750cb921805cdc4f8198da0b8ae7690a810edb9580407797bc77579599f0605f62ab0be0e1067d018792f30629418ed3f143444700fb762058c5c17200feb7704dbd8998a32db9d2c15baebf5ec17622735ec32395eba3a0407b676b3eb2e93f70618d581968bb41963061fc18e72b973c2b6e9c8241ba72109056a96a002e9c8c1 (cond (Nat.blt j 13) 0x7b2ff6ac1da73109056dc8bc3b65ae9ce81064a43258c6012a3c9ed86a041870433012984c599c6e40060941870064e45b06e419675fa0f30ab0679d7b8d1803b2d8c1120231ebfb76a042d403fb2c415fd13b77513517c2bd0618c18e212307eda64329042c04b00062881962064d059c29819e2066a8eb0197c2710c03b2e5012f30670730f16e05fc6b87e23773ff07207a1ff52c00182b4ad0658019321650a40678019a826f7f35e71819361441677a166773963f47e0ad0a9066c0aa9f334feca729051941e01ed5bb7258ca411290765a9012a52a83b2596010a0066f019a426b7ef5e300edba504dec1975063ed4b369c842410ec94380466ba06607412b1aa36d7e0061d0488ae429828819a936f6002e5910132c0b94218065329ca81c94d72b043a5d00183d7f60bf5e70e0372066f8196e063d02e4031cc941077066cc197b262066d419ad37d064950097b9aa8da4fc41f07cc0060edfdd1fc1d819b2065e8985f9419b4066b17942f82fc192406498196c1c1ed1c11a07c83872ebf5ec12a46643ef0e50e895b843a05ecc9dcafd8fc02a108c10ecb85804bc18e616e90e810b40e50b601ffc186c062a818fe06488196600cb98506e571cec13605f35b93782745bb2b5063e0b32adca86490419e17ac061d4ad8ae37218ca412b663bb9ec86a043ad90e010f0ebfca6a040 0x17802e5d4010edb7580419a22a512b68b4265b1067f01869db72109042a0ca08c819c1a65063c832e992012b6069b84d72b05ec839eebb5da81bafd76a04ecc4fbb2ff5ec13a684cb72a043b210e010149818a44418b03b30cb9538044849ec3d03cdcfc7065e16a569c19f2060fde6b5fa7210905294fec03ea1d410f912336e7b73ba0ed943805c86e82c194db72a0404ff061f4187c2818a93ac2751b96af3f63f40ff7b373b6ab963ba2b041a0417c5e07a8872ba1b04d9836e1d2010019620076311057e018207ec872ba0b04d8836e1ce0100187d4f700cb9520418a03a30f226c00b985704391cbc1b818bb0edb858043d01bb6e58ca41065996d45c430ec963805c3775f07e600186672b062dc1ad6cc5bc19640e072512f09badaa419606161257b54c0061b4187a0bfc9da86a04dd06e2a190ca411220cb87480432e19201fecba29076e1c8241863ba2b0579c193a0139c18600619818722e26fa0a86fc1a21ec56c16d062d8837316918ea4db43b6a12011b00fb270fecba790432e10e0184ba72a040370c9da64a042f02e038855f600183f17b56500ecba304186a36d5fa13b0a264e9470e03610f41611327b5da812610a094ba72a042d00060d4183b1383a2272065f8addeac2c04f02bc4e82b80060e8182d4bc1e11a7061b8036a1d41270559b4192e57d7af66f67313933c)) (cond (Nat.blt j 15) 0x15770f21ae5419c188ef00063a818f75791ec24a63d0755fb009653205de832e542010096502045c896a0176e1cca415af068a1cac8bc02614c8107f2ea72cda8532904192572507d0ba560066904bc69ced5d0b50be3818374f0015c818f0063bc8b032e546010096512058d078c1ec5b0b9802ea1c410a3566064ec8e0ec5da5c9d6a42d81a221a3079066804acea02c42e81929060cd3b00063ada7fa0a22370018f356d0638c18eb063a85b4b8d1901a45a41e41e85081a3a5ef22765fe5bf42848d80063895b018f207807916c2e206808406dfc1dc5a0187c06299c0c0063843562657062857b41a38015a818e0066b401d084412bf4604681253c02590d01068d419e90e2061f8f1432e18e010cb8658048a938c18b0b9da86a0430608c18210ac0b0179015904061e8ae918c1a7b22d370063f938420608818200ab0af1780018776351eb1610668ae7610a810ff4a90a90ad1760158418bf061d4add0e1fe52984f89f18cc5804fc00639818b2560062f45801ac5d0ad84f02e1149dc0d00ecb97046f10d90f9b06b06c124178ecbfd8b042941c818a8eb8fd7b054e83ae1960110197f539642a04df41a28061c6e1b5d2c10018bf7730650660064321076e190a41db863290419670669c606ddb87219058cd7dc6cc0b96d74b065b2dd28173c2800628c18b7531062a43fdd944c5d (cond (Nat.blt j 16) 0x45065c6a575d2c117f178016d4691fbc18a9061845e59dc4b48cc4adacc6800064c96d0da45e47ecfe55bc4b03b254e0112963517e0629c183f6b16752310019245b21428c2901aef063d01aad06c8c032e594147a4b2061c5cddbff2e7b5ec10698c3f4dc9ef1ec85919066e43ae54e0156213c016b802e594010edb658046b0c886a1c1ff4a3759c01812069e48069b419ff104997981a3f0f907c066f432d90e0108fb4a804063d405aa063f87f5a6d9b8600873250578c1a3c2ff1a95760771ef7b37af06a210c88986b80b64d72b0592e9ca81061d0ca005a50648cb069c995561a52fb47c4a41a123f7397350c1abc73b26e57c50f9dcadbcd8e41a38066062cc2bd78c19b6161c9ea86a04ef40064a568c19210648018f723d4d46671f62f91a30af0b00b73d6f41a36115c01c47a5eb5ea4192e5bb52c142b1fffeba729040063f41926063f9680680bd91dc8e9cc057381f30ac0ad4116640b4316e81a3347f734181a6d502ac5f0f881a02d5b3b9063a82a839c4f06d03af27ae1a81865d21b06e1fb4ac1062ac0063e41922063b95f01b41b87bc2a02a4c359802c085b6068bdeb100a71782f217c0d0855e43d06c170690643be0018ed0648418f957b3cb318fc1dc414617b2f147247a1ee0a61770a70a806c06d5fd77d23572f72b39a94a1dcc56d41a2e7ab0c3b6a1a013ff 0x106fd81a7b06bc41c25064d0a067801af306abc1ab506cc449e532e0e8163fae0ca4163c0e5864ba2b041a6c1276fb001ab17a24bd5f30db651805b8419e7062c5e94196906aa81aec0fd0fa00b7325052ce532dce8100dcb7104034197706ab1df52e01ae84a6062b5dadcb58a6552e8ec1c9db65a04325506010c9521805ace56e9ca810f40f10f24ab43f95db72a043b65520100506dbc010196200b9754040097b8fd805ed065a8a6fd06bd036e546010db9548043d81f019756af4781647776ff066dc30e6069f9895f8e1cee8ac14330ef017a466f90db9658041aef0f3065c91d5bf16d4585c8836e54e01067e068d6d92f03e7276e1a817762bb42f4280aca86f74b041ab2063e405e4065898064987901abf06b9d746f3796fe4c43019f51b009194decde94ddd9800658578dff4fd45d4de0d3a51307e53f246a09fb45d8fbc4ec197d1a73f70178869c8a509d5ec4e80064fd785446c40fc9a95eec2e594a011721263751e006b8c192206aec1aaf069cc18f27667645fc5fa0b95218041979066d0ea4fc86848e99f51992904e5180e8450ec9548065729ca81c95d72b0488c5dc04201a41a0a95d72b045d405b9064dc831190db86e41abc063ec1ab435fcdfacf88243a76d47e23e2340669c05b87ea1a77ec7f23ea16a0ecb65804de4490f990f847e11a70d8e4fac19ba))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x124abc1b310609159c032e50810609419e92b5a63c72b0652e98e8156206784f2b1064848db2bb5da811720feca880400ab067d82a019e9067c01b67071ec19aa0985218041b2a7fd56006e8819b37ff0678dfec1b2206c901caa7f753606ff41be007f068d6532a0e8100cb940041b9e32f06ba01c7e2ad00a732505bc07d65529cec16ab94ba73a065329ce810719dab59fcfc9e9403729c4106ba41a2a068980372e841068c419ff0dba658049fcd8e532e8e81854a72b0402e8c8c106ae1600b632704196e734098410804cb5d00dc861054b43b6152011dfd403b6dd41063f298edcac12b1621b70b04984a621a0729b5cac1001d01af47e752a06db0197d7eb06bb81b3085db72a072b6dda8100b721307edc8424194ca63a07b6c842414f0a63db2b043b699601001ac19a906c9c1c3b065a818019e2067d81aeb7be52106d8c19747e206b941ae943b6e9ca412602610679c197f6f57e56340985418041a7f854a73b05be6e9cc8241a73b32b07ee9cca41dca732905ffd2b17b17b83b6196012ec066f21936cec1c8db76a041a7b94c863a05ca5058c8281863db2b069cac82c1063d00741abc0708c1ab67ad4e806dc81af8070b0193b4419e794cb63a0402d94c417a506be819f15fc5f8062edeccb6eb281a7a6e52e30db5418044fdb8729051b952e1ce817fc014066825cee8ac1 (cond (Nat.blt j 19) 0x17b53af3b15b807a06df1a06ce01cfe2e146c158854a71b049c01a7c5b1066911b252e98a813353ecb86d72b041b3d001bb626106de819f7073c04fdc841aa539ec5bfc186f068ccbfc186b061b41b760cb854806e3699681b85d72b056949fd5a4bf43fb25201ecfda8a043b21520185ca72a06172dca813261b7741a250ecb8480418d69612e98e81001b6f061881b695a3065d81898c69c2c1001a2b0a50e50a6c9da85a0400eb068a41b6b073841ba7061883b6dda011aa0bc6e912c0679c4bdbcc1a71073a9bc50e01cad06cc01ce2067e4183d5a006f8819f300dca8304183a065f81b6306d9c185a94b873a04a0a0371854b72b04010c40011e01c7ec18818e1929cec107e06bfc1a643a85e3579065b15cc32d50601832a70b04294037298c154ba62a048015a96a05a0006dec19bc072d44901ca206c941b395caf42c42c81b3f6e806bd5af801950441775381c00298c9c106611a5c891c86882c1069bd5f019750a2b63da2b0400ba06ce8182d5702c1b76066dc1cb00ff6e3069841c7d06c81b84182f067ccafc01c840c106ec419e206ccc1d80329c8c16bd50da41af636b5720a500b8325043b2996010cba65804193c3a506bdc02e188410d08c197f2edb63d71b05ba01e400b206cc8182556806ea819bb06db83a5185b9cb988e800b106db419ae0729c3d81c7406bdc1b2b 0x41a7b06ef418b05f3070d41a660750b3281b7d7e83e40f51c2062e83d9080013c069e84f41aa60f4069ac18af5f2070d01a65067c4187d1b072606dc9fb76e9cca410f8fda732905be1be9b90f8c8d01ab307526f06ddb721cca411b20ec8748048e4190fb939c0069d44e03bc1bb7062b81b81bb1181aea6375f76f96f56f70740cb6518045e04b8efc8c1f9daa18e032d9060106b81ff83ec8e5fc83fc19ee067e01ec3dc013413506ed018a75ea070b01a3d06c0aa06eb81bf0074a81a3117973b73d06a06afc20ae27b6386361c5901b56901d4013313406ecc18aa062997a41c2b068f01ac2a41a81bad0c036e9c416360ae140069bc4c41aa413206ec5cd818a45e7070a41a3a0690a7067074c41bed068b81d2717673847f062a01a07c41d21068c02a018a22782002e611c10ecb948043b6e52010edb84806e76a1681b9da65a042b56e523e1001a68069ec4a81baa06f981a27074805bdcc4187d5e0070881a330620a006006ad5e7e172f00c9847041ab6062801807a43ec1c41a38073e41a280a0061e81ba30a5dba710904b222578854b73b044dd2c9da65a0455badbaf76b041a38ecfdb8a051c85d72b0522ab1e8004881ba2061d56e01bfa068ac1b7c06ef81d41bb7298ca41a63d72b04032e9cc106a2a7333001b7e061c41b7806ee899419fb073d058dc9c1aa572506aa52)) (cond (Nat.blt j 21) 0x4c06be4dbddf42b36a0c824106edc4ed0a8006ad81ae317806fe018eb62e071c01aa14097a106bfd5e16071e0187f77d12d0c1d3b06ef81c34501d68069dc3bc1c7a4fa1018232380ba081b6206bdc1aab0e43bb4c19eb32023b23c5ee0a323d5e20a70a5001ab517406b885dc5e01bf7063a98b41c6f06a80f21e801afe577541c7706088187e77c12c00dba67041c32071e13e0036e1dc12350b7060b14b81bb30bd15157b06ebc18e64ff6270f0075941a740ec2bb06fbd8a4427d4e40a006980eba98f5c6c12c39ced81b6606706f990aee575cac1205b001727fd060a4240187906fc8a777127063958a01c6a069ed4841901c4017106abc5b81abc17273e3cd06fc4900a873305de41af757606ea818e1061dddd44953e9888bfc3ac1bb8070b01d60069bc39ca8c18e362606fa81b290ec0e10cb941804184025504812a27f90792b516816700c96540727b6168127b064b4e961535cec1a85d72b041b2e001ab416a1c9f01c250759c1d690dc9d2ddf9038c19302b006e95fd09f8fc8010c4081001aa5141c6706f9c18aa341ae67fada85439043f801657310c1be3075941b75574da8643905bf84069ec18a7001aa116372f73006f841be30758c7074d55c9fe026150a016fc964a73b0418a406b801a78fa8543905ca95e01b760ed965805fc1ace5936cec10f90c18f9004f41aa8 (cond (Nat.blt j 22) 0x12bc315420a06572e12810963108072e39cac163b821a040072a81508420109821080549ae0b5c6c163b842a064f2e0a8172b001be47b840f08052e46400c80bd3fb2e8241fecba190403fb2cc17ab08b2918001e806c7b506d1e906cb1e991c4c46d070e9707c4ae35ea1e89ea818e7066d41acb3e8374071f818e306438cc01a50a550681397a00259098106cfc1b6d096210805206747b00cb8670403ea1941fa86219059c3e994ca41582f01ba7001bb60cb653805ea50c000627ab0631bf06c881b2877c4670074101051881c2f301c47009543205df1df818bb066a5f3bc36800cb65404c8c3e0032e140106ccc370aec26d55bb1c006fe418662ae1018a6006e5d7760954318050f0306fdc1864069d8254c42010628c01b669dcd0e81c275905b606af01ab606cf01be51be018646d5dc81a3300954240432550e017720cb8528048e5db41beb06f840190844106ade18ae86c10719425484201181b7400cb932064f218a8193ba72a059c7f69c864101bdc2fbf69c4241852a71b0401a72dd913d00108408154ba72a049b89c59f3b2fe9ec10ec543805532dca81001aea067dc9c7b2fea2c12a000196b0648ccb55fc1b2500206aed1bc00c19a300206af4e98017a06b945dc1ab806fe81bf4068bc18ed630601c7a5922c3d41d3d7a306f801b215a006ed0a0c4c908cd542d41863 0x166953ba42a041b6606fb8bbce6604fd6f5779771b5da42a0432d48601001baf06ea43a43ac9941d30065941e41881af577e0678c1aeb4eb073c81aff00cba75041b20069c818c1cf506cb8187464a941af06f762a082c9191fe4df1acd6e41c613253b42f730006e9c39c98c3a58a4e56f074f32135cac10d39a57210e817f65b6001baa0e30e44e6072c41a2c66006f988077e02a53a16b59ba1535cac1520073a01c3c0064101041b36861a70b0429d4ee186810edb53806d535cac14ed4ee7656eb001b7d06e8c18252390096536041ca54be072a58e01bbe4e8071d57f9fb53ede4f95f9316420a04284006de82e57f1bbc4b85d74b04bd84e8032e1501701c751705a1523173001b770b60b906dc17e43b6e0a0132b00b84210548c1867521070b92b87fc036d91415f1b43d72b042614c6012614edcac1071f800b206dc1fe01dbc7e3653ba2b0596e90e8152e57f0738c1c7b00a4325041c265f95385305ef2ea00b8423054d19dc183e1f642800fec9406572d0e8163442c52f96edb4a0407f006db81b68073bc9e57c14d01bf90c96538041c707ec074f81d3c62e55f91ee81923066841a3106aa55c54bd2a4186900a8713041d2906ac81dee072bc1c61072cdcedd9c1abc06bb03b6d8e01c9edb6a04186263ba42a048e43fb24e0129497f9c84241821a70b057895a610a9c2c1))))) (cond (Nat.blt j 34) (cond (Nat.blt j 28) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x47b402ac13006fd41869530073f41a785340f5061b449d7e4573706cb1ecc7a04a02073ac19380f30f637d065e1b841b6a004bcddcdd1e81cb83b550e0154db72a04012b12c06facaa0a9c18616b6061957d54c048c3ac1b7252c073e43c41867061a4ba4e845129cb5c6c106e8de99a9c78c79d52e1ca81001ce4064c419330ef065c41b3f4f12eb76e2e700a904a018652e5061857c54b03fc3c81b3006cd02e9c860100ba7220402e9c9010fd06bcdf534a54d72b05dff2fb6968106c8c006fa01b2e7b70b207b075a4197e067f01aac6c1b2452407d079a81d2b074bc1b3806ce81b68062b81ccafd2074dc2b15fd9f820f90ab526063a8006f9c1bba07a074d81a69074c81f01d2e06d9c1b2973006cb4973600db86105cb4532f4f93756eb7b907007f0985308064f2d8a81637b62d71b0400fe2780fb0fc06bd81d2d0729c1c75642a71b04ebd5a4394390dc03983a429a14b5c6c10a712a079003e49d43e01bfb06c8ddc01b252fc141cae5380e50e3862a71b064ee18a810e6181dae76196811677236ff1266e35285290718c02717ac00a8645059a168d4964ee10a816fc0edb9380458c006edc1c2c0f326c26d066bc3f41e2f072c819eb4f306bcc1d38065b41afd7a60a106a241b7306db55d01c7c47c06583ba42a065ae90e8147f0edb838041cb7072ecbf40194c9c156a 0x113c334066fad9368ac100a7203041bb03f306ea0fc16940074b9bbc1a90d48bc02eb2ed1712ee172070c41c3063c079a64ee90a81162130062a95c41d3e062b018a6062b8ca81db83710094215040290854112500a4103041bb268cacf8c26ea748a98f90c0dc44944ec006f94da04901bafb62da1b0402e72e616b070a81c290fb0e4076c81b7506dcdf89f81de82e9506010690629c18a3061fc4d04a95b94cc4a41bb006591b36a942ba1b043fd53260c1be1872d71b041d790ff7e97ad06c072a41ac016707094b8c1c2616606288ef018a056b1263670072107041bac566074cc1aae06dc9b881c681c889c2968578c2a02075dc1be82c1cf1369061f401642e11650708c18a232236506ccc187e565074c84bc18a006dbdef01b6d13606d1340cb931805de419438c0254c4810cb853805dbe14f5c6c1171001bfe2bc6bc07188d801b2e06aa01b6c077f432e1ca0153b872a042803075bcd06d7bd500369c4c15ba065000194c94106ed41bbd06edc1ce60ba642805ab95ac1d7b075e7a9bdd2c111ed32fa99681fda7209056d0006ec9f8c7b81b4182906c06cd96e401342b113506fcccd4186e535074881a7d0ff061c0187273c6e07b82a71330f7071d81c3b070a449026b1070dc3f41dac6e6066d44075981bb706ec41ce02b9001bf906c98e81b94e8406af93b872a0436e19601) (cond (Nat.blt j 26) 0x1071bc1cea1ae1b1071d418f77357be06191bc41dec078983e98dd09003b2e1010fa00ba8600418b8063a17ed0068ac1aa75f95af074981d685ea39cddd914be5bb5d28196ecb4a041b79064f401ac071a80250c8c10098436041d69076e41de5070981c2a060f41d33082ed8c02e418bf62b06ea800738869818ef07095cb5ed81c23077b1ac43bd1d4183e1dbbc1cf872e075c018ec061a84164078d9ef818660ec653807b3f69a814aa06eac1d2c575001a32062dc3b2d8e01a842109044b80070fc1cbc1a01a306ffc3a51bc18380708c1d2c077db21b5d2c17267af4b672806ff0e801de56aa08cc818bd062cd8ac1a7a671005fc1d2a06fddee90d018384616fb5b85fc072843b2196010ecb53805bc41822224da6f74b040072d0bdc5e85ec18e3070e41de212b0f44599402e9d901062dc18b3062d45915e95f86a06a41d6706b918e50904ec3e48c84f03fb216016aa0c1daa08de41bf70678c1bfb06fd41bf107491bd418b0071ecdf01a4bf59a5e72a702ec02f31772f4178070f418b113d578062cc18ad062d5985c885c0306dd01a84ec1d3306680f944f9ca419e006ec802f21762f31772f0070f0cc059998418b0577075901ae163613c062c818ac062d01dbe16807a167185b9981c84206dcc1a44e81d32065fcf904f5ca019bf06ec40070ec1d633333eb101bee065f819a0 (cond (Nat.blt j 27) 0x4186e060a02c01ac1e6e1615539c182e065501936064c8ead7e46f97f5b881ea8060d12b86e018b80d0ee9ca810f2066e8199dfddbc94fb7819aa001ea6062d818324b9076c81a21075c372190a410c2067f86f01a3e070c83809f4007a9018b407599df01c0193a062e01c4182c06bd40072e48e003b21901076dc8710904706d653871b041a391b7007c01cb5571ecfd76a07b3f5d6810691e8115329ca814af076a019f51b3068d41c29dc87209049cc8c00072c47a8032a1c41dca7109055e1394a2214e9c6c12e51aedca7209041a2f001d21072987947a0d89275812e4b4061f5e7c1da706c81db1fec1e3bc85d74b04187a07b803b2dd2017f3077d41e296ee079bc1abe06f989841ae200cb871041d7e1d3995c92fc3b214e01132a35d2c16b20eca858052b17e81dad00cec18f00eca84805a9dce419b20738001bf3391bd065ac3065bcb6b0065f5ab84f818ee43b821a046840071eccdc6edbf5aa83b2d8a0146f119b418eb6a314197c0b75e9761079f86e31535cac1ecfda5a046c803331b61b77ee5f45f66a000b542304acd794182f001c751b43301b7331063f4c1c3f528c186c34e075d81aef6f7075d01f2273f66e72867e063d018ea06390186e061c81ab306abc1bb7367641d706a61374a16a866000e9534043b2d0e0109653080657b5d28153b420a041b7e065880 0x1064e8193822a00a7103054803a82b41d26feca1090418661e713b1e8862ca1b0420ff7ac06e0b352c001c2370ad80230073b01cf43aa22e06e801e7373842e077a58c01b28065ac19673e062e1f36f707af41c7e06d881b3e1f4060068d82a40073b48bc1cf33a922d079c82cdcdc1e740a5078f82981dee0a4501f2006dfc036e9dc106b903b2dda01081de662d06c94196806590ef58ac7c1bd01eba071ec1b3f06cec7c5d068cc2980073a88a8e988b01972079bc1efd00dca77041b7b76b2ec072841bf95a94eb10507ccc1f31064c019bf643c72b056ddbc41da106a065854993d5be53cc706cb9dd0196d665071e01d7900c865205ec5d9081ed4bc5b71bf1df916ad6a4007398898e888a0196e06de1da01e6b06ce81ba26ef075fc1967064fc19370642a34f15244f36f75225b506cb1dc85071d8196b663075dc2a5ec1d8c1b701ec4bb5b61be19f8d6a96a0007394898894e8489c196d2fa06dddd9c1e6a060d1700ec654041fc7f85077c589019a05e0064d52e372a0ca412a04ee4f06f4075f16c81b294ef0eca868056c81b2c63fdca432905ef9ead68d694022237c060bc1b720799654edcac1006532305dd5de81d2062a076dc34b2075dc0190c48163a071b5ce878c01fc1fb1e16e5854c72b04f440074d01d351f93761fa072e47f02801c41e2b078fdc90035d514177f))) (cond (Nat.blt j 31) (cond (Nat.blt j 29) 0x5ce418b107aede83fb288641653ca2b041ff3953ba2b048e41a7b52e429064a048c029085c163807db42bdfe019755fc065dd9d819ad263075988c49a4495580990019084c1061062985ec18818dfb41d730f47ac2f800fa49c8fac1901eb50f677a07adc1f6306f881941b2806fa019818c1c60501fb63c1ea507a8c7e8b06ee81f2b06e901bec077847e41de9066d4197d73800da862043b2e1a01141af25fd7b7065d4196d603a45f1cc403b2d901da8421906db2a128100f941dbb066bc1eff7f106beae7b29a8106806190f0689c1a250e70feb938041af653f0eb65380403bf268074acf84f881eab0ec77000d8742041bb75727f207ab01f38681afd6d8070d44079e819cfec907eac7bd9061d818743c80688402a084c1181c30065f4196700ba725041c655f21030098ceec1ba066b07df81e23073819001cfa1eb1c2881819ec19a6163076c9de806ab147a8c9866bd7c1db10669402613b83ba23f078b130e5061c09067ec186e93ba62a041ea507cc5306bd94441c2e00b9723041fa306ebc1ea276707dc48899849ac622e2ba5ec101cbb1479f72988641dca821904c85a6b8066801dac008ececc1b7866307dd81dfb448c400ea072dc7bc7c003b3073dc8dcd06bc0e1f7072801e25061a4a943b2e4e017610695b8dba721907729c86414f700a721504196f00ba716041d63 (cond (Nat.blt j 30) 0x10b1266001ee3074a0481ca41e3172e072a019bd001dbf4210758c193a0ad063f01bc4d41eea076d424a57280710729c9d80076f81dbf2a32a64202a4101ee9060a81da67ff00eca84044981db30ab063e81b418b27ad0f507be07ac2fc4915c41dfc062e14dc6b5a8db909a1db321b5cac106bc01aac0b85a5001dbc064d81f7c0609c1ebe07b9819e6066b8281ca41ba30e10fb0e3001dbb076e8ff019e83f9074126442a018f706a068f0193507dec2f4182607b941fff07ad44071b0e2660c20ef077c41af4067941c7007f06406607f988a803f8074e01daf07ad01a3b062b81881ee47f606a9c3801c6f06b6b90632701a107f941ca17b8060001db908f064cc1f790609018ad07207b8c491ea04180076dc9f0fe41c4e064c848c29418f406712d068e4029084c1649cc3b8899a807901fe4066f55a81b7a001db53f70678c2e028c18f206507eec3a81dec06088182306bbc19a8064f8e064c86a42066898943d89b0f0f7062d89b40076d0fd828818f10640d4dc1a3c2231a072973d066b4193342c001db4076cc1d3f3f527b27927807fe01eae07194723f0ff2828418f00637ff062a01b41ebe7a31eb42b064c9cf04feca719054d47cc2a01d7a6b5077c54b1b91ae5b990d8842815651a0062b06840076c49d81db03f2275074d43f0707e063b41801a81eab071887a10a0192f 0x402e9c8412fc07a9c566352700db7410402dd0d4100dba45041d77073fc1cb5341aed6b300bb41db2076941a34075f81a31079f41f6d075c84981b2e6604242f807a8c282aca7db2b041de5079e01f3c061bc98729fb4ac166c07581100db21304766006cc41ae909831080402a0c44108ab4007d9c1d6c663672b6dd28106eec1d6fba3d21b0402e52e3639a43b21b041d6c6a8073d01bb8731b20b06936dce8100af81df7076941a272e107d801d65077ac02a15041ca5d74b040329d401076e0ed41db66be6f6079dc1ea9108c98f84c41caa2cf4290f5cac13e796eda4a0418b7001a2107ce81d3f077b4914f913d0f94036e9d4100fba7504187e63963b075872936cac13e400adc1f36074ec1d6393cb72a0484f40eca438056db2935cac100acffb290a41ecafb7b0657290e813baa43b72b040067d03725960156b06280187606c9c0077901de54262ab4232a94252ac067c81eef1307b407e6c2c81830064fc1921063fc18b907e941d058439c1a6613a06fa1acc1fe6079acb1850fc1f2578062fc1be406584407cd41ba4072b0c9c1ba822b639079956b41a380ee07fdc183476393b542a0419b806588196677a43b12d73453b821a05cd00077881de14234222a7075984b5807b064f02bc18fe0711372020f907bf0182d062d81eec7b10679019e0066f09e10e5a9c9b1aac1831)) (cond (Nat.blt j 32) 0x41e7b00db7400418003b6d141076f9aa802990c41641aa56e5061fcce76d90c24106cf2572d928156c6ad5713b857257300cc81dee330072881ab807ebc1de2069d54cc1dbe07992e190ca41864b72b0558018af09643180418fa0074311041d7c06ca992f207689772c5003f6dd4186cb74a0561ad6a63a2001de9069c01fa8076ec1a6e52c079e81e3d0a0f402619001964a72b054e59e01f01b2f595140077981de2328069b81ea1061a1acc1fa5076e01a6b529079dc1e3a0a1cc1eb1062c018637ef51ad01c78071d2e1bb52c10d45e50fc96580418f5062f59c40077a01dbc077841de0325069ac1ff80709c1c7500d7415049c41fa157e076c01dfc07dcd21c02dd09414802e1c8c107473a07aec1eed00d7211041d75ba4ed2b0418ef5be53553e062899eb293b4ac107000bf81dbc077881a64076a81e30079845077b818f1065672071d14dc02a10c4107ad818676fd06be41d71ba7ed2b072dfb4ac1063a94c16e40076d0be8be41dbe6a6071981aa007de41d7e076981e2c067ef257b52c142f32307ab8400db74206572dd28153066807ac0a6f7001db02f62f41c1c6c741d7e074981cbc501af46ba00bc81dac078acbd01db9076bcbcc9881f72076941a384f6077fd607dd01d79076841e275d4898077bc1a019f496cba4a057b4fac02e90941078c81de307ce934291c1be9 (cond (Nat.blt j 33) 0x1001e6b7a7002863009862404007c84035d8841001eff0087621040078d4035d484100df802d0c94100df00290c84100de80250c84100de00210c8c100dd9aa803755a4001e382ed00dc00215054100db8021504c100db40150c58100dac0150c501001e2756900d9c283b075d1cec1de6081dfa06ab41eb9079881e7c0a1f01831063c9946506dc1ae400789cd9cd98283a062a41e6107b80232c060c01b7146462900d941e2c36607898da01ef157707afc1ee16f30a0ec1c6a072e01fe5077e01aab569079c81e7a25aee172e928100dba42041e38dbafd7b04307bf81b6d765729062bdacc1ba9062c41efc064c15d98ddafceec3b21920100d8d2f440a0f01b1ad81cbd072cc1d6d0a0d01def079b588d5f018327ad72557f5a0064c9af568419265a25a3001e2033f0a0cc1ebb06289bb5b601df206a941eb1078e8206da18890f5df4182907ae4300cfc1eba6ec0a0d01c63401eb809cfcc90c941daf001e23360077f81cba0a0b81dec077a81d6a730072c01fbd077c01aa35615ba1c036e1d4100db865076e10ca41db643290418a62802e9918106d8d5dd5e15d0192a6b5579063f95e95ec033a077f8ce41cb806b801fb9076f81e6c07ed42b43072c0197276dda8107bb81e29363068e91bc0077c8ce01df607ac5b8c282b070e819230a0a41ca86b7077901de207589ca1b901ca4 0x1060b81ff21b016217f12a066f8025908c10029c2981a70068e1fb005fa4a0732011f5cc805f70678405f606ab004792b6011e0f840477062ac047606db0047585db64a04047385da64a04047185cb74a04046f06dd4046e85cb64a0405e906df805e706e8405e706e90046906e9405e5060b405e40629c05e346795b543a040467a43db2b04046506fac04613a00118c8e805bc954ba2b0404601b2010fc18bd010f90ee18a81010e54dc043b064a8043a0629004390708c04370709805ad954a71b0404324b2010c6152886c1010bf72a15241010bd598042f075ec042e7a2010b41d7d010b01d7e010ac1d7f010a81da0010a41da1010a01da20109c1da3010981da40108b72150641010836e15064100ffbea15064100ff36a150641001b6377d001b620f7001b616b9001ebd43c001ebc67300fd8fc003f50609003f40ba54380403f23bc001eaa360001eb0064f003ef3b4001ea74e0001ead064bc007a94bb8007aaddf403ea0b543080403e8060a4007a9c26108201001e7e73900f91ea8007aa59c4053d57a001efa00ca76004007aac032615c1001e7600c985004007bcc480006c88fa40079f802e1d001001ef2064f4007bc402dd9141014c002e550c100ec402a1514100ebc3cc007ba46dc0079e803260dc1001e723b80149c02e54dc1001e6900984340400798dcd403a67a6)))) (cond (Nat.blt j 40) (cond (Nat.blt j 37) (cond (Nat.blt j 35) 0x42e8194293207d8c1a3a0a1a829f50085211040210844120021c84c100542160402e1c9010a8895d9191df1ef42402852c819792fb5370679018690028320b40a19071340eb07cb51fcf06ba08c02920066882d41f6d060e41e429e10a7bc282a00cb656043901c7257314182907ae81d3407f0a14390648c29a200ba6420552e086810a1cdcac196709e85ee400718d4d9cc8006fc4cf5998007cac282c0ae64292607cdc283e1610e7069067071ec18240054214041e81ec8a438c1fac07d811201f266c3891e018ec5823c652d00282a067060881e81a42b01a81ae60650797355c292407cd42ac283c13f07e8c1aa61fa00dba7304036e98c16ea06ae01a7c060ac27b2060c1bbd4d9bc1bc400a86eb52a083c01fa0060a81fa206a8cfa5495bc149800aa95ca63a045f16d81c1b9c00a0982fc18380a4b01f3107edc3f0a1ef0f107e9c1fa5503d41f3d06fc01ffc07ce41fbf0a4a82a22079bc1e6d072cc1f23060adff01c75653c72b041c418e7063901fa8065cc2823369073487fc0372584106ad03b654e0195d864a065769928106acc1aaf0ed8538041a7263b7fa95ca64a056b9afc1a05d0f0658c1aab079c81f2eba4d72b04007cd01be707fcc1fb60a5d41eae07c804f01875081a2c173062fc1caa7f3001fb50770a4801f3306f99a903ec1d41eff13b17d0c4e81ffc0b5 (cond (Nat.blt j 36) 0x49dc1f6c34293107af82986d02a77074981eba0a9bc286d42a193bc18e3060ab6a19064106cb1eb82e11f84bb27aa168152ea8ed76a04192f07bac007fd89cc6c02a7307489b081ef0068dc1ffe069e01d2047507ab1eac007fd49c81f6720292c1af0a9c81d2107ad41ff31420a6981ea5075dc19e577e72f073f51d108c1a77001b73126064e01ff427107d9870a4ac1ef407ae02806b82a71074801c370b00af54ba71a0529c032d9401127067cca4ae07a801ff65a806ccc1be30a0e4b4e73fb075a0f98b9c1eea07cf0eb01aa930d001ff126e0a6fc490029504c100a421104193307afc1f6100421030429250054211041eed07ac41e41eb307e9c69c2a6a073e45c85d81ee100da727041ee8066f019b106fa57ad4b69c6810a70a60ed6538041bf70ff067ac025508814a507fb55fc1bba0a0c24f190a814bd3f1074f8ef0af41ee007cc8e881a7f642ba1b043b6d920101ae818fc070c1bb800a3ec28ff0a58c29690a4ec1ffe07f901f7c07de08ccad41c2f0e306490283b0ff3a9078d019670688c1c96c4381ca1ca76e98864106ae83069b51a16e24f298a8101c9c1aac076326002c0386e3b5da810a4e838c394293e46e0942108041cac0f30fdc9eb85a049b41d317a6db862190653218a81067c8da4207fd41fbb5350af0019aa76f4b84b2001ead17116f17307fd42838 0x4007b901b77070a4fc5be81f7e076a8cac01ea464074fc283d0028342b1141ef21ee0aac47b02aa90a8914990060a0ef81eee0679c2071dc1c6d07b9019e90028332b06eb00b6532041b7308197606dbc1ee0461007ac2aae074f41f2b069c81ab30a0e400a0c0ab41ef40bc07e882aa50829418d488296730ab8c8000a0bcab01d3b16106eb81f290a98d3d81bb016c0ef1a207bd41fe91e90aab01ef30a5e82aa207cbc1d290a298283706ab01a7006ad819710a2b81f232bf0768c19f4062d5fdc1838068fea3f5da81339ecfa85a044f800a0b0aa480a1166074e01eec07bc028b30a7f028af381d200c19a516b0a2ac1da01818f506cfc21c4f93cc1962067c43c41f200028ae0a0acaa070a016500864270428a9073f85a41d7e1018f116e1b107bb81b3f074d829fa06d951e44f17af69884241a62d71b041a41f74001cfb13c1aa0a09ca901eeb06cf01ba6065ad6f44e4286e54b862a0579c1b6106dbc18ff07cb01f72065dc293d4b64b94b70028252a207ba41b3a07b9c2a7a06ed029f540c06d836e39dac1b8db76a041b6c1eedb86419051c428a11340ab13716116f075d827b77ab4fc4000a29002a195c10a29c021949c107ffc9f01f714829361b70690a5a829ed132dca541904032a1401074a41ee13ab0c1ef107da4036dc8c14223e601eac1a324a04f10050a1f41ffa)) (cond (Nat.blt j 38) 0x10ab941d600a4ac286206df43d01f2806fdc2a380a7fc1ba9063d81b757e3741a78338060f3b2bddac106e884c91dceec297e3e407198cb02f1f1bfb4ca62a04df4ec8186f0028652e2075c42aba0a18c2a35294dc2e970749450c7e84dc1cc1d6f1a407db41de70a1b5f821929c6c10a38cbd02c93ac1cfa0ac0028632e00aae085350b8541f21075bc1ef30729823ed6fb481ba4101ef107cf419a700286207bc81ca511c942a327bd0fe1a12bf075b851c2ab75340b75152d88681153d4207efdd88bc41f31073c4fcdc9400a8c027bb0a1801ef00fc17f2bd0aad455320b5494f87e82abd06b890f4fd028686222f007bb828bf066901a000a0fc1eef0fb17e2bc075ac029c844107cc02ab30d4c02cd053c07284019085811f70aae8283b0a6801aee07cfc1ee74304f153543506afd0e8bb57fd0cc28bc6ad00283c2b91f60aae41d680a0e82a2c201eec081c7f2429b97b7060c01ee642f4f052f06af90c800a0ecae0707bac507bfc39c7d42ab80759c28390b0341cfb07be4bf81f2d122073e45c14e443e50cb5308053b81d7e076b0a00a720504cb8197d5ef07cfc1fa30a2801b7a070c94b14b8fa1284297042c42d0028382b50ad0086213049073dcbe81f290fe17616c073d4307b9c7c42ab40758c28351b31461c197b5ed0a1f81ee506de0f98296e46009be81ee152a42a42b (cond (Nat.blt j 39) 0x10a798bd81f2907fac1cbc1351365601ae1ab5610a1cc206f801bfc0a3815bc29b00ac0ec00707ca04d06b47944d43072ed4fd580bd48c82af51a207cf021ff0a4e429a707c9918819af110f419b846806180182d0a6bd0981f800a0adcbc1f27072e800a3e41ce10a3b41bb712046007b982068ec282a0c1f261330040a3e01ce00a3b07f0293607da41fe1066981de7066d46c000c28f7072fc28eb0fe07b904801bb51fb0a4d42828364061a0bc41baf4a40a6acfc4183c0e91610021e8002a620a98028f90a1c81c211a50a6f4bbc1d48b88b02ae707cd81f32075f81d82aef0fe06e9c286c3829350a3d41d01d6a06bccb3b9201f2212e1b10c2a2906ecc192006dfc1f207ed066d819c1e81aa23620619829230a3c4c841bad077984f5288f9829a93ef060e8cdc39ed329ca811e93a83bd061e800a1c0607c804b06bc6942a600a3dcc072067a428e32ed076a00218c94100865300429310a6e42a3c1a10710720a1a01f320fa075e8286c7260630a7c436e18a017e8c9db85a0419b0072a41ef60a2cc1efa0a3ac1bb3077815890f829a30ba00286b0a6d8ba02a3917e06e06f0a3c8706d102a3b06790292e0a1a420ba72317d0600797e6077b400a1a8b9c8982abf1828ed1c28e9643a71b0428fa1fe0a5f01d7533c0a6d01f2d06ba8ec02a3717c06c06d0a3c01ac03219401222 0x429ee3c69ccc028fe1a40abd4297a23a0a5d029363402a190c10a0e8480006034694cb88e029723a40a4d01cfc0a4a0293c067c41a341e767e0c28311361ea3216990a810a0e04b00782932073e8292607bf4b1a332c2360a5c0e881a3267c12706ef98b02a34067bd1d01eff0a3a4bf86b828631033f4081fe113e13d06e898b54d007429e528688cac28e82350a5bc3acca58b02d002260a3d87dc5884e87e81fbf1a9060f5fcd4c806c81a03290a4b48bd4f0dbc8cc296d37f17953b0a78c296f0a4bc1cf70a48c1a2f6790ea00dba650419eb07bec28e52fa1aa0a0fc28f60a8c898029be17c0abb429725a10ea93cba2a06e8b5c6c107fd41a6e06b819f8fb99fc5844f9fbf6d9086411a483a642a06e9b5d2c10140a4a01cf00a3f08b029663428bf1829e008dd97fc19e5077dc78000a49c1cef0a3ec50a6fc1ef60a6ec8ac29653028be00ba7130402dc84413479c29fb0a0b0283206df41f2e07dc028e90abb15e1b8c287c139853cb2b04efc6f01df300f1480a2e8b1e50a7e4282a2270a5859a418685fa1cefa9c6dc2c116c0a0bc1b7a06da01fa30a1dc3b618a010729c1a6d0a09828240a4be1b6dd28100b1028b61c78429f50a09888c293d12c0f300dca73041b761320a38828730a1d41ca406f887f15c4296e0a6c999018f2fba71090419ba06d8c3f001028fc0739028f0))) (cond (Nat.blt j 43) (cond (Nat.blt j 41) 0x10a5dc29b5074fc296b0702a93e71e80a89cdc42a7b0a9e428a06028a406fbc293b501a776f5342a2b5a45ea5a793ca72a04607907f846dc51e2ca6d74b042971131479a62b71b0698ac42c10a3a8283e0a0d869481ee72606fcc007d07e4c287f0a5c81d3a0a598f07cf41bfc2760a6c01acf881a2f06fa82936202a265e51e336c0a9d16889c95fc02e084c107ef02b38653cb2b0428f16f4070805bc5f86e95f01aa222d07cfc287b0a9d028790a4e0a882a201be0acbc29b40a6c019c68190adc6c1642b10b07f6dc42410a0c1bea98b6c6c1128001dc9bc29a90643bb201a281fe1bc3650a4cc6e42b2a0a6bc20620a1c059000760a5a81d320a5c828672200a6a8b0a4f89b829a80633ba1c1a6a6e8ba6210904287607cd01bf3068986d4029909410a590019084810a198286aba6f74b041bac06616506785db62a041fe66ed001c0506ef028b90a1c46c82b230a6a1d1b533e0a58802a0c8412670a684ecc29a30acec1c829fb0a6cc5a8e1650658e57218e8195cb63a046b5b89b8c293d6e90b546507f887e028b80a9b42864173001b191b133a0a98832e18a010a3d898c297d3af1ad0abf829a30a5fc1e3e3029f70a6bc584a1ab5c293b0cba62805fc0029884c1068ad3cc1babdba210907f6e9c24100b83230402e8c9c183cba2a0419380a3f8193743c6330ec862804006213d (cond (Nat.blt j 42) 0x570028e70edb74804e942b350018839029e62f307acc2aaa0aab828bf3d89c2baa3b20aae8296f0a3b49941eb7076801ebb070c029ac060f8ec0297c0a4b402e1894100b8321041f6f0adcc1dad0a3b48c080ab88032dd1811850a9a57bc1b7193cb42a040259090126b00b4213041d36069bc1ffd36b001c290a4982abd0829a52ec0669428b00a2d01ab10b272f76d06c06fdc00a9a02a200a2ccab8cfc05fe0ae84ea4296607ab81c270a4902830082a670a7fc28ae101cbd2b70ac816a400ba617f42ba03a80a594ba7b6dc864106688282e0a3881d750a6841eac06ab41a6a72b26506da428ac421b70b041cba06786db42a041bf17670140b607a942a7c0aa8028b10a9a8fc89b4407ece18adc6c1082960075a4788fe8e8d6e8a9d3e48b829f906ef41ba84fc01207a9c28c28bb53401107a882a790a9f428ae0a6d42ab300cb7660432d90a0107ac07862db1b045070a81ea30a2e41bfc075b14c2a18842410a59f29f6c6c10a8d9cf8d06fa3ee9c8641002b02a600a4dc1d601b9074e8de81dfb5b127e2254f00a7c01bb406dfd3cc00aaacabc286200db6140402d840c100b621104018840c107f982a2f0c9a41cfb0a3f31b6dd2811300a4f81bf22e7079e419211b2002901e740a9ac2a6f0a2809902af5078c81e3007a8825908201231370073f078ccc400a327b2770a89429b7 0x5c9c02420a4a4cdc29e40a6cc2931291a8292138020294cd81ef60abb42af10a48860a78c29b20a4c0907be81de342eba642190428ffa864219056881c710a7b5d8c2ab10a7d4296e06be51a01e41d7f070fcad43b61920107ba41d69c6c42c10a2e801220a03310ab80fc01ef507ff4cb42be80a0cc9ec1db65660afc19941ca0070a836d94e0166506fd15a003220a8e0bbc007d0a884287032e067fc19ef00a862105b0a3fd64603821068850a38429233ec003f4292600a865604fa81ffd079d400fb0790aa9c1aac2a7076dc29e307af906e657b0150a3ecca45f828ef062b028bd074c8fa02af00a48c1db60a7881874653b72b04cd42a3d070ecbac60819ec06794c3a42f528007617c0a2ecf982921076d028ebecbf74b05b993c61b2e928186cb42a04e806005e028b73e20a39c2bb6ebdd2c106bb432e90a01003c03c41bcc8028f24332300609472363bf0ab9c28fa0a3d818ec076b55c57d81aad061ad6d461e70a3936d0842410bc061db6dbdd2c12eb72d070c41ae30a8cc22a806788293a6be4e74e90028f3067896f019e3cbed74a042832003b02a7806df01a7d278003acaf82a6b6b607fb001c840410a3bc2a765ef069ec1ead276003a429eb0a5d01d7d1f6075dceddff41b3b0aebc28ac07ff89908b8010840411e50a9c0207f9c5d50a5fc41b2207fd40071e41d2b)) (cond (Nat.blt j 44) 0x1240290c541437005ac1a342ab066c036840ed84380407ec7ed0a2a50ad0b01ca84342e727d428005a019ad84db72a04a89f890c828ad42e002870072ec037290c17e94302a0005950cc296e078842abd0a7c01f2e6656b32a306b812a129c1dbf072c429ae00590389907b84afcaa4aa88a81eeb2a24a70a7ac9b029af110065f4f062a8b9158c1e20dc87219051994f41ea2864ca2b0582f20a8c918c01615889c9fca9c1ebe0a7981d33073cc28a22e400dca230420a4bc1a2807aac29e90a8a0890013f073c429e4508949f4a901ebc0ab9c20a5812841df326c061ccb94bbc1da35818744600132240cbb89ae55328ac107cc029a6072a4013c07ae5122208ad41c640aca89e840c0077dc1ea60a5895fc2836002e018b47ea071d02b829e3077a028350a8a99f90ec00b70a6f81da10a8a50e990e842c1862da1b0428f0011e7b69c8641065ba9cb6c6c167d061e81c7800eda8404b731077bdf8c1a26062b41dad2e31429bc0a4d048a9cac86c10a3a4287100b7103061936cac107bd42a20002b51c403f6e94123c076f03f6e16010a7f478d0b8012c0aa0a1f460a4b42ae614fe82bf20a3bca9c9c59bc6c0282d0aad01de023923a06406180ac8af01b7e063e01ef30abe078b721886410829b0061c46e19d81de706eb1495ca400a0a45981cbc5a4073f829e20029ae06ac59c81baa (cond (Nat.blt j 45) 0x10adc029b3073f81d300a9a82bba0829ab063006c0b12f4172f033e07dd82b394b2130631560004b8a356069e428210ae9830a6c41cfc07ff429f90aec1e36033907d9c1f31a72b10b041a770a5981d92c04800486201fff065842a6a4f0069d76e98ca4107cb802a18c413600aaf01f6900440a9c010bec010eb80142a700080a9dc01c2aa80060aac401c69002a194410061a100a8646040105fc02a190410020b09c00c400217c2e4002b370a5d81ce9005e81bd74680adc02a250a68c1e36063d1627027a0fa00cba6604a0aaacdb043320a78829e4073941a60fdba729049801fe7072f0bdc1a6b067a81c7937d082aa807cd4cb01ef90a9a019214fa76757200192106789d995c400adb0bdc2aa83ee3690a5fc1e320a8f81ef50a8842a3219acc207f8c2977068f4507cd41a622ff002aa73680add432fe07bd81f340a4f82a65fba7209045a41cae060900077b4fd8af5080fdccfc2aa1001a392be07cc4fbcbe801710a5e81e2d0a9e429760a7f02a75363069941deb068f4aecff9488cf41f2a0b0982a7f3243f53f40adc4fc01fbe0a4f829724252bd422068fd0841f30005bc5c09989c02b660a5e41e2c063a82a380a7ecbec19b436e068e08bcabc1b24063d8be01c24071c50f0bdcfd819e2077a01b210a6e459c2ab4069903142971fdba329049901ca10a2d0bb14ec007fa48 0x4008306e1532ac0020670a7940065245a524c43c1b16382b734ec72f0e20db86480418fe073c800c1d7b0020a9b4006d34c0622c2381841904165068802c93a17842f401e61644018818527c421150d38a70b32486ba72a041c257280a6f98a02b6d063e5cb42f14989c800c2a2f00340297e0032ea0050d49c010206656f006641fa40071be3370061bd3220051bc33700407ce0010da800ccfc015298014b900101e6a0030a8f80082a3f006cd239410e98bc42ae5082e429ac27806fcc024d60e942ae4))))))

theorem ok : empty (outer blk 46 700 47 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 46 700 47 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1146 : CC8.value h 1146 = h 4 7 10 := CC8.value_turn h 4 7 10
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2219 : CC8.value h 2219 = h 8 10 11 := CC8.value_turn h 8 10 11
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v2219]
      cases h 8 10 11 <;> cases h 4 7 10 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1146]
      cases h 8 10 11 <;> cases h 4 7 10 <;> decide
    · revert c5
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_case2Proof
