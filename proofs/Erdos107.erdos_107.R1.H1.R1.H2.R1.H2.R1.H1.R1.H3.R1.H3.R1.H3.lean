import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1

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
  h 0 1 2 = true →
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
  h 0 1 2 = true →
  ¬ (h 13 14 15 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro p1 p2 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7
  by_cases c0 : g 13 14 15 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0
  exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1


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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,true)],[(566,false),(3567,false)],[(566,false)],[(18,true)],[(3567,true)]]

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
  (cond (Nat.blt j 22) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x10028c0372e8c1002840372e5c1001fc0372e541001f40372e141001ec0372ddc1001f803661d41001f003261cc1001e803261c41001e002e61d41001d802e61cc1001d002a61d41001c802a61cc1001c002a61c41001a40372d94101300b98630404402e6184100f00a98650403402a6184100d00b9761040600321d8c101600c87610405002e1d84101200a876104041a00987650403980098763040440372d54100f00dcb53040480261d5c1010009875504010021d954100000003c10087653040100372d1c100000027c100dcb45040100261d1c100000007c1009874504007f00d643504007d00b643504007b00a64350400790096435040077008643504007500764350400730065437040071006543004007100b642504006f00a642504006d00a642104006b0065427040069006542204007400b632504007200b632304007000a632504006e00a632304006c00a632104006a0096323040068006532204006900c432404006700b432404006500a4324040063009432404006100943220407c0210c90101d00843220406c0210c80101900743240405c01d0c88101500743200404d0006432204044e00643200403c0150c90100d00543220402c0150c801006006321504010018c84c100000033c1006320304000000af04010c8081004005210204000000df0401084081 0x4012c0fed87804012a0feda680401280fedc580401260fedb580401240fed9580401220fed8580401200fed7580400fe0fed6580400fc0fedc480400fa0fedb480400f80feda480400f60fed9480400f40fed8480400f20fed7480400f00fed6380402350cb43280402330da43280402310ca432804022f0ba432804022d0d9432804022b0c943280402290b943280402270a943280402250e843280402230d843280402210c843280401ff0b843280401fd0a843280401fb09843280401f90c743280401f70b743280401f50a743280401f308743280401f10c543280401ef0b543280401ed09543280401eb08543280401e907543280401e70c432080401e50b432080401e30a432080401e109432080401bf08432080401bd07432080401bb05432080401be0c921080401bc0c821080401ba0b821080401b809821080401b60c721080401b40b721080401b20a721080401b008721080401ae0c521080401ac0b521080401aa09521080401a808521080401a607521080401a40c421080401a20b421080401a00a4210804017e094210804017c084210804017a0742108040178054210804010584019085c1003167002168005c85b410c8420100400fedc604000000ef0403fb7101002bc03f72cc1002b403f72c41002ac03b72d41002a403b72cc10029c03b72c41002940372e941) (cond (Nat.blt j 3) 0x7ae988641008d36e988641008cbb6588641008c3b6188641008b8afcba661d8864100b9e61d0864100d9fad90864100d97e990864100d8fa990864100d86e99086410088cae372cc864100887fa8c8641007ffb68c8641007f7728c8641007efae8c8641007e76e8c8641007deea4c8641007d6a60c8641007cee9cc8641007c6a5cc8641007bcaa661cc8641007b4cdbf98c8641007accd3b58c8641007a4ccbb18c86410079ccc3718c864100794cbbad8c86410078ccb36d8c864100784cab2d8c8641006fcca3e98c8641006f4c9ba98c8641006ecc93698c8641006e4c8b298c8641006dcc82e98c8641006d4bfaa58c8641002277006c8bec8ce618c8641002276006bcbe08fe1d8c8641006b7f94c8641006afad4c8641006a7a54c86410069f654c864100697254c86410068ee54c864100686a54c8641005fedd4c8641005f7994c8641005ee994c8641008bbb72e8241008b3b72e4241008abb72d82410088c8b6a61d82410089bb72d4241007fc8a661d942410089ea61c824100ad3698c8241007fb72e842410088661d44241007fe61cc424100587ad8c4241009ee990c4241005903fb72a01005883fb6ea01005803fb72601004f83fb6e601004f03fb6a601004e83fb72201004e03fb6e201004d83fb6a201004d03fb66201004c83fb71e01004c03fb6de01004b83fb69e01 (cond (Nat.blt j 4) 0x1431650b0404ae326510a0403f8edcba990403f6edcba690403f4edcb8690403f2edcb7690403f0dcba7690403bcedc97690403baedb97690403b83eadcb97690403e3fec87690403e1edc87690403bffeb87690403bdedb87690403bb3e0dcb87690403b9eda87690403b7eba87690403b53bfed987690403b33bdfc987690403b13bbec987690403af3b9dc987690403ad3b7eb987690403ab3b5db987690403a93b3cb987690403a73b1ea987690403a53afda987690403a33adca987690403a13abba987690403a4edcb9590403a2dcba9590403a0edcb65904037edcb965904037cdcb865904037adcb7659040366ed97659040364eb97659040362ba9765904036ded8765904036bec87659040369dc87659040367eb87659040365db87659040363da87659040361ba8765904033f369e98765904033d367d98765904033b365b987659040363a987549040361a98753904033fa98743904033da98752904033ba987429040334edcba19040332dcba919040330edcb61904032edcba619040327331d98761904032532fa987619040328edcb519040326dcb95190402ff3299876519040269edb6419040267320dcb6419040265eda6419040263cba64190402faedcb3190402fda9873190402fb98743190402f9a98721904023cedb621904023a2f0dcb6219040238eda6219040236 0x1a7c864a040535987b64b0402e7a7b864a040531987a64b04052f987a54b040528dcbe63b040526cb4da3b040524cbad63b040522cb7d63b040525987d63b0404fecb5d63b0404fccb4d63b04057fb64d63b0404f8cbda63a0404f6cbd963a0402aebad863a0402acc4d863a0402aab4d863a0402a874d863a0402a6a7b863a0402a4a4b863a0402a274b863a0402a054b863a0404e9987a63b04027c74a863a0404e5874963b0404e3874953b0404bccbda62a0401f7bad762a0401f5c4d762a0404bb987b62b0401f1a4b762a0401ef54b762a0404b5987a62b04056598a432a04056387a432a04056195a432a0404ad879542a0404ab879532a04053b4a9879432a040539859432a040527642ba1b0403e9532632ba1b0403e7732b61b0403e5532b61b0403e2a62b51b0404fd642b51b0403bf528632b51b0403bc62ba61a0403bb32b761a0403b8862a91b0403b7520632a91b04046f987a61b040434986a61b0403b1832a61b0403af732a61b0403ad532a61b0403ab4f4632a21b0403a9532961b040437461876951b04043f872951b0403a2424862951b0404bd642951b04037f832951b04037d732951b04037b4e4632951b040379328751a040377532761b0404be632b90b0404bc632b50b0404ba632a10b0403f0861950b0404be749210a0404bc548210a0404ba547210a0404a1))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x405b6c9fed7a040664dcbea7b040662cbadb7b040660cbda87a04066398cba7a04063cdcbfe6b040628d97fe6b040626c97fe6b040631c87fe6b04062f639987fe6b040620d97eb6b04062bd87eb6b04062edcbea6b0405fad97ea6b0405f8b97ea6b040623d87ea6b040621c87ea6b0405ffb87ea6b0405fd627987ea6b0405fb87eba6a0405f9c87db6b0405f7621987db6b0405facb9da6b0405f8cb8da6b0405f6cb7da6b0405e2c97da6b0405edc87da6b0405ebb87da6b0405e95f3987da6b0405e75f1987cb6b0405e55ef987ca6b0405b697cba6a0405e187cba6a0405bf5e9987ba6b0405bda87b96b0405bb5e5987b76b0405b95e3987a76b04052ccbfed5a0405badcbe95b0405b8dcbe65b0405b6cb9db5b0405b4cb8da5b0405b2cb6d95b0405ab876d95b0405aecbad65b0405accb9d65b0405aacb8d65b0405a8cb7d65b0405ab987d65b0405a4cbda95a0405a2cbda85a0405a0cbd985a04057ecbd975a04057ccbd875a04057acbda65a040573876cb5b04057b987ba5b04056f876ba5b04056d876b95b04056b876a95b040573987a65b04056ccb9d64b04056acb8d64b040568cb7d64b040566cb5d64b040564cbad54b040562cbda84a040560cbd984a04053ecbd974a04053ccbd874a0402f353acbd864a0402f1cad864a0402efbad864a0402eda7d864a0402eb (cond (Nat.blt j 7) 0x4c06952f5376fdb74d63b06dd7592c17735b95e36370087544047aae1f592c10691a5eda543904406a13e069012b52a92a54a54c41adba801d94d413ae3a636e73c0a60fcb878045fc1c4dcc1a802e191010ae5a60fcb768043f2dd201b76d95b06df6a12814ae84a953a0404a10fecb28043fb2ce010fecb48043fb2d6010fecb78043fb2e2010fecba804c85e1c37db6ba37f33f0771710630a1fda865904047a6701088c79c3c43a5c9d1b53ec1810ac2cd5fc6e4684e95cbc2e1d0a015f8a97421904066f2fe17a3b2191b0ef90f07e06c0780721cb16b895745f62912cc00becc00eda95053d83f6a5e010fda98804eb03a99b403b699414673b92f94371f31ab1751bb0b873280402e1d1017255a7327610a055b17bbb69842412210a986c10b984280404692f617006613048938000017c166c6e14651b900ed965050b9ad003594d411b11631671236fd57f5655755e7984a63b06a6150e414ab0b85428044c2995086410000001fc16a0325eda8659044d83f6a1e01011810fd0f52f92e0be800000fc167c47f36133b3294bf642ea1d2010b763080402dd91010ba8638040194c00153ea86d95b046ffb654c241019eb72ffaac1017a32ffb6a81019db72ffa6c1017932ffb6681019cb72faa6c1019c32f6ea681016fb2ffb6281019b372fa62c1019ab2eb662c1016e32ffb5e81 0x4af005ab3e90a13af5b15e30f7000006f043a9cd5cadca51b802ea5d817a952d3b907b0794f777d0eb22b22f1ef63749bf8ef46a49dc7c65d358ec15e25264a80b9742804d7fd06306e1f3854a62b042e6152010642818c02e61001061984a62b059a5ac5865a0ba75480769f996c1975a63b06e369d28106a742a61b054c9842c10b900ea8781c74cf804f957b3b90710bb77b7264ff06b4e90bd1bd76f3bf43f5a16ad1cb954d63b0476643a80ad0b30690b542b871a042d4bf4006a7234fc0684e676c1fe62642c0b87780ba1be5783b606e1ba3bc6f737c57e5b05a2693d91a3b6995241974a63b047d91282e550a01143f2e16010b91f8985a64b057e47842d9ab5d984a040b85d64b06e36a5681629954a63b0404310ad542761b07995086410b97548042e1d5201d97e65b04ddae365d2811400a67660a842a56c57e6786747bc7acb54d63b06e1358ec12c3f2e12011b13711a7985a63b042e1d4e010b8532804c8806ea4e307f73f4236be13713b2bd0b7610804321d0a010fcb328048c88d12e3b65842410fd1df8d9b49dc3f2d52010b54108046b46a6a5d506414f60c87548042dd4ca013e8010add8681742961b043f2d0a011e2001a55fc4c403658c8153a07101ae92cd4f43f2dce01b7d963a04247b06e06553712d014b0da83f2e620132f0fcb7580402e5d4816ea)) (cond (Nat.blt j 9) 0x1da4e53b0405b57653e53ed061edcfdb84182006e0cb8628044bf2ff662816b3d96fe5b0610e546c184a963a056d81d0c4201069d84e53b04018c40c11abdba865906df610a81ed861090432e9ca016f972a861a040665101a589d2952adfa0cc432e1d2011a0472cbfe98a04300bf0ac99b805277344794a96270076525040194848162147f4e57e21635f763f06352306432bfe95219044acab19a87b4d953a0558c57f6ea546413ec27674a952a0429cc82011632f817a1c07b06392a7665b4d873a057c0a13c34e4a03b23a674a963a061ea58e8113f1760cba4280432e9d201dba7659069ee18a8142a761a05b95bd4e86d361ca8100a8c18132fb017997c145ec42e1367b14b446e0ea43c08ef9ac9ab0bc0bb83b5613501e915bd5c83a99bd7f559df857ad0b44d44c4025d94c1dba96590402a591816644725f05f61c18320097432059d5bd5ed0029d91012a427ea76d95b0502c942f1670e9842951b042ea10a01017890904b11b17a90d97a1198b9838d0d04ac3f2e8e012cae6eb65d2812f86e818bbaeb654e810a8742807b6544241742951b0405630b87f37a056b5691f7d86e95b057a805615b35bd5e535df82d90ec2d5fc42dc3f2e8a010fcba48043f2e9e010fcba8805094b9cadc036e9c4127200dba81059cc03b69d4166000eda85075dba56c142ae95320906eb61d281 (cond (Nat.blt j 10) 0x10b9540804313f2f60121432d5020147812600a98550661698ac10dea80060c98ad3adaa45dd7d4bc4dde54a986c100b532405e8c0063893a1a99690f89df988879018a40608c4944f4eb4d973a06d365ca815ea972a61b0421cc82011bc124001807adff9a949f57f4182a6234e36a116f5ed061cc5edcc44a86fd9fd2f421d082010f8c8d742a05509842c14a076a1b80cb98280660a986c1006e41879060917f52f59ec5a579c6eee1f596c10875328049d57d529432e60e010cb9848056e6629d4e811b70cb8328043cc02e10d017380f40f60f51ae01ff17d52d59cc5856fc18652f97277f24a12bd2a31b1061c46cd4d442f12e50cb8758057b83d615298ec112e0eb01e8818234b26701ae0065417041877eda651907a9950e4100a6525049889832ffa9a81061fc1a935a1521635d54ea3b05de032dc8201b7d542a046b0047900d98560418785e057cd8ea65a07657a8ec16200b953280407fb5ea5e96a406307763c66666e1a80609c1e44fc01d951415294eb4e34bf079061e41861061ad9a429c02550d417818ac062a9c99bc1bb9bb0321cca0176d431060b81e86b2df6552810a207b06e4b000ed95504fe432dcca01ed54219041a04b45e969c21b94ab2c00cb87280432e10a013ea0f372c6beba8d54b0432ea1e011aa4a0cbafd9b04af50aa546811daa2df690a815bd 0x11631b50002a611410618819aa062edad15d1cc88819f81924270064e95c95e17d018af0658819360e72733f23b07f67b67b47e20ba0875428049a46e86c14ed7739594ccaacab4ec5d95ccdeac02e55001c8d974a07236992811187e61ba2cc2e0678d97e63b04e0b9732804994998518c2c182600fadebc98d4d517336efedba609041c650e982c1942a61b0650e986c1514c5d82c1202150c2011b10b98528043f661601528431a04ad1ff19b317650a81d94e63b0400085431046bc2614c6010730018303bc7a023452600db98005c8c18a467d53d6fb1e9667063b4df4032e60013285bc07e0cb9858047b662950a8106e1a47b054ba63a0550dd86c1754a63b04698210c420100b95420432550a010d95428043a40365d5010b42aa662a54b63b0767ae9681eba6109041c9ee4e0cba75807b6e9da41feba76907276e96810feb988043f72620100eb95506d5398ec162fba7fe6b049d373ee968154cb63a0437150a01012db2ebf9ac16e1629c8d542a0755398ec10148818394be23854b972a07b6e986416004fb6b96bd2b55b7061898ec69c03b698416341f6062d98907e1fb87d63b05fe1ae43b1ad53cdbb5be53dd5e5f9df8def4192b1331710614b922fcbfea9a04bd93a003fa9941b4d982a057fbf9950e41382e5d4e01167472070d95e63b06d3654a81107a951d84281)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x10018f66ac73607600c985604c9ccada8c021d488106c0725221b82fe066f8196976200965350510cb965805881ef81a34068c818a6061c0150c420100853240418ec2f5067eda431905530186b066a91ed1dea610c641066c002e9904100ba64305ba0380183a57e87cba4a04036e9901db9ea6b053fc3721d601edba10907236e5281943ba1b04000cba9404bd4be4ef4192ca97431904a6a21703b472e26b0b607614199d0e986c10f4c8dba7a043b721601071006e71769d281eba731905ef01c8000da74504e060d001d0c4c10018b85e07a23b0065e919018345e67a4666768a98421904b9019eb060943260ca011c2bc2845e818a0061f0b4e4a42b61b05ac5da42a07236dd281da4e63b076dff9ac16e7016e1de801d0c441431760b07b69cc64113b6d84241a43b61b0454b9061d402af527610a06569cca8118037b00ba6130660ed86c10ea528310a043254820101bc8dd9fc89b41921063b56c1db95f0df16c95a15d159032ea56014cdb6632dd2812fa72e6e263862800b743505d0ed86c1a74b63b05d0ad86c107598ca74a04369d0a0198a742a06569d0a81731b60b07b729da41060c818600fdca9804180bc436a14a016aaa85b64b0769f98ec10cba828060a9cc68100d8d4c55d4032614810dc9858043f721601536dceba9a0773fae6810c97428041b3fae98641 0x50a975439046f32765d6810c954080407ec7e3061e402a18c817e600ba86505794eadcb402ea59416fe00a9632048b91a41a795ff4bf7a3eda951907aea54641ba95109058c81926063f21d2a4ec1c4da93a041d0187edceba8a040065c1ee10d01b019fb0098543048ccde41a39081dd0d4c8dbad2e41cdfdc1b41b80065b81a6c7b6061b1dc8de195368ec1061dde95bec31d8420106786a5950e41068d419b442f0677b743f22f341861060e71f6e9a81c85d63b050bf2369968106d00c875405fbe9950c6410634c01d4c8812f013e2275f71f3473c84d63b05b89c908bcbc909cc42811b687b965a0432108201060c4ffc1ec6dc43e1254ca8100193f066d1eb4da41a297a74236c19ea1a166b671429060cde95eac88ce943d590cb9548041a00325950106221f95efcaad29f67a99681b9ea65a065ee99681063a8361d520184d953a0763ae5e81061ac07a242a0c9532804214c8201953ba1b07ae54c6415e4feba109044d80064c0cf85c819a577e1f4a95431906552e8ec11271f06ac245b1d52e8ec100854020432150201c8db75a04372102017f784c963a07727a9ac100fa8196f0c97548048a97531906a614c6411770c85328061f2e5681c8db95a043721d2010018fe065cddb07881d4c42010853108059e0ac021d502013e1549610a05fa037215201edc96190617258e81) (cond (Nat.blt j 14) 0x1013add6e98e810bd26c26a849753a04d8c19a50019f42b807a42a3fe081c019702b63b90af53e0019f30622b706bc4183f060e41837079429060ed2f418e700edc9404183c4e01f800dc986041a663fb0a70dc9658046908c8ff83e11e832d8420100b631105eb120dc9548051e403725d81063a9fc028018f6060901ab677a068d5da83b92f9681dc1952e8ec162587cb65a06572d8e8174cb63a061f2d8e810953108040371d08100d974604192694cb63a04372502010095402047fc365d520197cb65a042f03725ce012327f032c2290119c9a82be5532cec1060f86d49f8310c42017390bd4ad46d3f973f7bd5f5dc4ea3b06132d8e8185cb63a04037210010fec848043614ca01063a7b27e9ac1d8ec95a040066c819b00608983e876033f06ac1fe818b07b63bc0660689c1a0021951416e1067e9fddff4019040c127447400dca9405ed5123c241d5042010aa068e402a5d541a985419041f8182e0af26e0a90aa72a2200ab33700c8654052e49d87f81a8187b4690e3301f0032e8cc100dba33051ef236e9a810aa00906a95fbc18a57ab34ef4ec5b062c5efdcd435d84201333067edfd019ef7ec470061e90c9fc91e8900754330401d50dc11e2754da3b052f58bc79018ab32954b963a075fae9a810628d0fc2e5ea76dfa9ac11740710053b572d067a1f95f9d1a4187342b (cond (Nat.blt j 15) 0x1001a6e0c94208050a14c681428310a048f0006100984340419e198b754a07235d52814314e1cb7fe6b075d798ec1062940069b8cc91ec99c1ab706cc11e095b806ce0ef0b88ee5989ff11ccbf01bb877277c064e81ae3062f10a018a65fa067a8f8edd758ec107800b753504196400b743107b6d0c6412419385241019f0166780150c4c17c183276e9e8127b00193f47100a6545056c17c819e27787f423d067a8efb2176d2c10c98528045bd2e9fb9d6e9d2811a3001b72068e97b819be7747f072c1f813eeba6209048e2dd50864100b75430419e31f93b71be001a3e068f11a16a07e8ab41aa976c064a9ce01b205ea00875400436a152012ba00651030421d4420106a8c19b63af2fe62e087310805f9cf9818e90076100041b22532069c419200dc97480432e5d2016fc0cb71080432dd520100b73110402dd444171fc1f89bd170cb532804a9402dd4dc1975cb3b041c13434300261510198a754a04ed84c8deb7531906e9d4c641753a61b05ec92908c003726081063f52bf67ae9e8106198785d72d8e81dcfeb7a04371d5201001a3b063b818ec30261082014ef47d06195eac8969ced86c1753b61b06129cca811250dba84806a16d8ec10018e55f1066b49a10a98e457a54e901cb832ea52010638d0941ae5061fcda419ab066a50a2529d4e810dc9848053951cde869d6d86c1 0x59332064c361f98ec152306f8c1b6206c17fa98424132b5ec36e7e653e4790689118fb65d464136b465069fcd8b1365ce81064a0006de01af545206ec01bae3bb6e9d6413ef2887f256252b5990674fe47406089976a52815fd06cf0d0b769e201811f01fb6df996c106075ba61a043a04c8ad1eccd94036e5dc1065067f019be7660db984805098ba53a05e239069d9f013b019ff10006e94519406c5403b6e9410dfa53a819fd00da94204006db01ba200a974004029d51410b406700cba7404e3c026191c100a9640041b7f5324fb193b9fc09f654219043faa5201464ea7f65b054d419ed066bc700dc9810404f50ba98480589bb6ea5641013998981dc006aec1b7607f0d985480436dd520164036e9d0100ba751040298c5415fa00b8753053ac806bfa616986c143d975a61b05e4340aa7a13295a798b753a049d713660e811fc181a39328510a04006a959428751a050a144281751a60b040063fc1b6606f0c9854805ee019765a400ba761055ac18732ec069d5dbc19b5063d50c81afe063dd18c18e163f00b7630041a2e4b2ed65439056dc3f2612017b600fca9405edc1833064d403261101067a01a200c9842804f95dac89c032e9c4100ba75305dbc29c029d5001ca7fe6b04298bd432e95201062d1caa94ad86c100853220479c7e0594a532a0498369798ec1069ab13694a81))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x106ed819af4fb065e55b59b4182f063bc1a352d15bf065dff9950a414e337b7ec3ea3a037c480061aced56941a2d068fc1a6b569070a4186d068ac1bb4066b53e4197756b66b061c49f569c182d567066ac7064b418e919aa5d9c1a6d0698518168c183d292e01abd10306cc4dccde002e1c9013af06be00063ac1ba60b04bc0ab4be012c832d50a014b866f00186c3b0278564cba654905a8c19a572d0638c186557f068e41c230619c1a2506eb819a74f3065c5595994182756106b0639c1ba200edb950418360fd9848071766128106ad055c2a65ce986c10a354b973a052d52cd2a8f4b1dbea95a040060c01864270062f01b7b57a06481ce81af637c53c06ff01860067f81ba7066813b0196a53e63e0608018e006cb81b22363c4d982a071365ca815ae06598da92ccdadef0ee8dc0db313654a8101100a7613041aab32f32e57b00a7655055891d5880036e604198ba75a04bb42840366148100db856044078273070b9de81af854ba83a0529836d50a01001b250706f9983a61b0662e9ce81777548732a041afe0c54208050a1cc6810ac731a60b040065bc1b7f5f8538534dbae98b04187101fe83068c07916b01962334064c8414cbc3897c038cdc9fa95891f41a2846718dc0746a064b8d9c006df913dfe403661081068b81bb34d459706ed473f556853171f1e25aa065801826 (cond (Nat.blt j 18) 0x1060c53ccff0fc0320c82014eec8da73a0419b37f72e43b6001ba05ac071b018b0069b81bf7067c14f019ba5ae420062b818b4064c01beb070ecfe02d1a5aa06eec18705ea6ae5e8062981ba806a881a7000c9842047b15c818c180187f1dbe41b01aff1830679c197d7750660e65215201419548948d99d69d3b018793f03f55290cb4208053b8edcf9c1b280a506ab8063162b0d3d4194025d51c16b800192b5a75ad4fc6e753100dc87ec19e20c07418a73f15e106e855b01bf0067a41b77072ec33711fa067872e7a9ac10018a53ef5bf06a941b69071fc2ac1a676018770e90669f1360ca81062981a6406fb419e6532c4d963a0403b6584106dc81cb607d06aa81816801c60066b9689a881c313419be066f068d8f18d18b189b67fa9a815250fe9848040361cd01c4d872a04fe003fa594187b963a041934c4d953a0419a543a7e967d4fad85e63b0713614a810c1bfa063b6a614864106ce804ff6a706094eb0006da01b3a071c018763e05b0069d81f01a382418680ba065e01b66574070d01878068d81bbf066e149019a2576676061f16c802e610813e7063dc1bb2070adcf713698e810ad064c8856e0c186037c4f037f06d3a63a73a9954a62b059ec000b87320402e1cd815670b83208055a002d69918c006cc4186d3b75a7069b5da41b2506ea8ead206cf55ac1c2b061bc1a2d 0x478d0e59a6a12d8ec11e4a75b63b0419f90dba82805094c42810da754804da8dbcdc401325e61e80dca848059369001aab7018e3063bc795d37313aebd96c1373001aa969abc18e1063b41b2f3360658da9c88c78c3f721201370371373001c740659d4e05f5d5e353961ab41a25071ec3f9eb418e106a8c18e706a941ca3062ad9fd9cc1ae506a84197f062f44dc4d04d84c04b01afd5621642018b706bac3b443ec5bf2fa4281633818655271e006d8509148e9ced8ac1c4da73a04006be81c21063901aa2062c2536a0e81069941bfe12212337a0609cac44fcc8189c4a42cbb5d4424113d94d753a0405818a4069e818b613045a9819fe071b4196053117612953b13d12f06bd81c740f712566c6785bc532062e81a7c063801a7e156e0c9c3fc3377086e53ec6c84a05fc01ba1232f23740018be069f146763d6e94c0193e52f062881a78062d04b41c6b17412712e6a4067f14e44ec35b606af01b240709419fe56a067a09b403215001062dc1a790638470b50a20018b6069e19a01974062801aba6a25b8071e0ff44e034fc06cd83fa60ed8ac12406a0067e14d41c6e0f1062d01a766a6064e90809e56c423ae3bf0a31a3001bf6062e41a77062940372a18106ffc19f85640678818bc0dba94804baa529cca8117eca7d63b04329d52010019f1779062cc1a715af071bc1933)) (cond (Nat.blt j 20) 0x106be0192295cb74a06577212815ab0dc9528043fb2560106cc01be03a5063f367b21281732b60b041b6c94cb73a0400a76fc069d01cea16d3cf91ff0193006bc81c73064d81af406489c88193a066d81ce10738c8c0698021d0881155fc642234b06ccc1b27101c3c066c58b95d3176a128195da84a044fc1b290f80648c0071bc19b2064d828dbe01a707f822c1a22c1ce60085422055ec032615013fd072edbf08181b2285c984a04021508011650719c192806ba818f63a057d06df83af176e12816bb842b61b04dccca40069a418bf063bceccdf52ac18f957a0cba848041bb06236213fc001ae93ad001e5bb81920064b18904e01881ae8062f0322207a78ec01845f4ec550a986c13b20019a65770776f006006b9818be1e5064a9bb018ba1fe6225786f80718c192606b9018f2072cc6f06f41a64072e84f41ce229bc8b6e46721bb0719c1aa606680e068d0c2437210a0116a64881d46d82c1a85c63b06a17186c117f1f40a75328047e8183106e86a32d4e811630da8328040064881bdb91806af818b21f65fa072e81a3c00a653504197d56e00dc985046c5ae81a7ca61b60b04ec80261098106ea01c3bedc610905b9418f306ad5994fb41973068b5b8c18b11b856b6eb072b44c01c36063e41ab7063941b3f84cb73a06132d4e81842c61b047b14cad82c10f984280436a10a01 (cond (Nat.blt j 21) 0x106bb41875066941b690658dbeddb41a29701c77066cca9c1d631e6076b5de41967074f01bfd073b01a2f066bc1b6d073a01c7d069a402e988c1062881c64a72b61b04d26c2818bb0f827e26706cb4a8c02e1cc0106d26206b80197e6a81681e52c03f72581985b62b05be01c6813d752b61b05dee529d4a8198cb53a042dd4c6d82c10875318040065e81b3e762067f88ac1ba632dce8127c249f81ba7063fc19730d98328040065dcfcc4b4a9c9e41cb406cec196573f067ec1a3b075fcbc1d52d8ac1063f960985328048854b62b056d45bd0062b0196c06895cb73a043faea60100dc942043654ca01065801b7ed9eb85a0403721b10f9854806172dce8106599bb018a406de81a7e0e194da72a04fd800e573a06ac81d281ab060e81cad064f9cf81cb7072c4197406cc81960760065e01d2106f881bba06d4227c1ca7065a8196873206cb81cb506bd01aa8067b81928064b019380ac00b8613049acf95afd0a8fa41e837250a0107080a0d98428041f81fc1b419616e70a0843a61b041e41b66069e0fc832ea16010c1be337195da74a04fa8fbcfc4072b06a85d52d8ec14ba98cb75a0426150a01001b23064b5513c65e6623e023a85cb74a04032e108100dc85405190906ee82550820154ca73a05532e0e8154cb73a041da1428610a04efa0cad82c13bc0680750621bea83c61b040 0x4071de81b20078801daa0fdba98044dd0801871369ca810dd81cf90b89803f214e013b40a03b913862862753106d8c0077a01af217d6262e3065a0988eec98f236e968126323f031361ce81077e419e106e8c2e08c17f86e215358ec1064b01bbe1b67604ba06bd870dba85807136d8e8117033b065b952184281a82b61b050a40067841b7f7a706bfc5b01a7d077cc19bb06df419e506985399ae436ea560116c082c48a4cdc9d93c00072c419bf06df5e941afd16a6b75750678c19b906ded3904a41dbd075cc7d818a56bb075ec1a3fb985439058e4e94c3b54ee76a3f1125069d8193c5fe06cd8add3ed7e83e43e8034adc1a81cab12e7a306bec1d711f4067841a3d073e81971465066ac03ae9941069e81b81aec5f32256372819a0083d0012c7a106be41d6f1f2073d8b2b5065dc19bf463069e41a01ca9065bc1cf8066a41b57c8891e9c19b312d068ed8d89065fc3d11912c0691d5298ac13a85f75832e9ce01feba60904187e073bdad01d74063f8325cca01175271531a60b07d94c424197ba53a043a8033f0c8753804e8c193001e071e41daf071fc489ddc1aef075947a0187777b073a819b106dbddf419b3066d41a31073b81d3e06ffc19a776f06dac1a6b068ac1965065a4406294aa5bf41c671512703818bf0fc0c19a106ed57765329ca8143142d06ae10b9bf80120775))))) (cond (Nat.blt j 33) (cond (Nat.blt j 27) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x4b301dba32b35ffc32a1d201dca865904811aa4d873a041b3a01d73b069f55ec1a79077801a39771061ad7c00076a41dbf7061c807181ce81a7a22b070e01a6a627069f15e81a3e23600dca46052073cc461606ad7b6e5424106cd819aa065f81a89072a9072742a861a0419b5001da506bd01b74076ed800a98420402a1d0010dba74804c073b5ccc1a73224070c41a63620069d55cc1a3706ac4329d8a013021019ba072917c41901b300019a3065de92e58e815f820045cbc1da806ed41a6f06fb41a7122b076a81db4edb9519058a0183eca7d95b0436e1d20142a751a06e1b656c10dba4280418e1001b6606b98a728069a07e41c26068e06f01aa6077e0685a062e01b266241a414029d8d0100a7624057941cb2065bbf6544241066b40075cc67245f1069995901a28dca7659069dae56c10ca7328041a7da7b963a041972001ce907691bcc1d3e074d01d32069dc19fb067e419f77e3076cc1b3706ed5a8c19e306c845a019f17e17bd06ecc1b35076ac18bd22e0a4073941cbf072e41e29077bc19c32610201263264681bf406edb136a0a811a0c4da83a041ab0063b81caa501936064e10c4d5d9bd4a4eec1881cb27a008743b5aa5243eb13b06db058807b906cc419ed06ebd39c6f1a752a61b07135d4a81094dd8b8efdd8dcd41af92750019ea06eb01b68064e36eb996c11f4 0x1edb531905a98181a81ebc1d61074ec19b1c7d842a06a52d4ec100da94404638036ea0810dba878041c6a87a962a07b6a59641001dfa06fa41a81be8073ac1eab075bc1a41b290749c1a3374a2c19b730d070e59f819f7073b5ebbb6dd964134e3c1cee073c1773d079e01aec6770739832a10a01cadb98a04f87b964a069ee5928100db870043f6e9e01071a8e63106f900077c81be106f801d31066841d2b0738c1ea30759c1841b21073fc1a2b571db6d6c1edb51090419adc7db64a0419aeedc7659041c370076547041ce000b75440402dd944106af01c3a72f079a81abe6691a3a8b964a041cb3edb9659051fc3f6e6201942b51b076dbf96c1c7d942a041bb6d94e53b04006ec81baf06ec523e407881c9c1e6206ac81af277000dba93049cc980a84984c06295ddcd5f40ba87280402e9910176c067ec1c7b00fda95041c301c1e70073b01cb0074d019f800c7644071f699281c76d95b0769bf96c106806eb019b45ef073d31f690a815f0001ba576606aa08238278061f17ac19f4071801de526a76e7677acedba91904197d76a23600a765307b6e996413b7064add2e98e816620cb74280713618a8106c901cfe001d3a5b806fec006476220206fe96dc0063761069fc1de6089b48bdd880076bc189d801aa0181beecad984a041c67070d48c01c3d069bd8b01aa157f0698c1de4) (cond (Nat.blt j 25) 0x107bc01b646ef079f4f24a065c81d3a84b963a042a1000eb965041c28181e01e43f729e01dcfb98a04eb96fe5b06e1394ec1070f00079a81c35079dbb721964100c8644041d316e67f52206a4473eba9659040079981b35072dc182d06ce5b919d43721ca0100c8722041bc1b2bdceb98a043f71ca01feb96590773fae281001c2d073074c81d01d41af207bc01db4074da1f2d9281063e419fb06da40078f41c2c076e01c2b069801d2e0a006db01d6a069d81eee076c81ef007b0ac7a16c1b306bb7eac7dba4a041bc1b01ca5071edb06d06c8690ad46c16641c1cf20a2c8da42a042f290ed46c1075c81d6c06bb81c41a32624063c7db94a060a50c681181c586ab0ca9428049001e350708c1d26078068071f81afa071d01ee6076a81a32068e01d2a073077942901b286b3441a2e0c87208040321c90107598406c8032a1ca0100a872205b674069740078c01bff076ac1bfe074841ee1076941fc1b3f074f41a69073060061067b41881ee3063071e41af563977438f071bc1901d2306506606e07abdef41aef070fdab931ea0fdba88053071f01a9a8c1c20dca9659054a96b51b0598c32a5ca01c7da94a060a90c681729610a04a069813e41eb2729310a0432a4ca01a93b61b040078941d41bf306fd01da006bd81c7407ad81d7a068881cf6c7d964a041b6f7680065312041c81993 (cond (Nat.blt j 26) 0x14e407c801bb6069329db2d6c106e0750da8638041bfae54424176cb95a04187c07398b06ba2146e42c1da8e95b0769ba56c142a851a04036991010dca428041d70280072981da90fb06ea41d2706f9c1de506bc477630fd074a41dad73a07af01eba064c4036e544100dc95107fa54424100cb954069db256c1061c0198007ac81ca01220e60769439c3a01f630789c1da7076a41dbf060fc1b7173007af81ab506abdcd81d81d2306d941d07074a41b41888ddf6c55d859a068e41cbfeca9659041abc474a4cb63a041d77d8eca4a04007ab81c7d071f03f81c79076941f3f0788c1aab6d8401c81cff0700768c1ab1732783f721e01232068068f003721c010748c380029d510100a7651041bb9076dc1ae34ab07b9dfb81f2972807ad81837edca6590773faea8184ca63a0403299101075b41d3f00d86440763ae9281126d86eb5b0418c1c76feb51090763ae5281dcaeb9b042842e81ac0079fc2f5bf41eab060b19eba86590460a2001e7d060a81b3c6fb0dca97804372a1e01a96cb5b061ea59281001c6300a864406a32d9281a86cb5b041a3206e800071883901f25077a5be01d69069dd80739441f906d8c183b6a40a80759c2a42a81b276f606e8c1da106ab438c1b67075848adabc54376b1072bc1a33182976bae6281a76db5b041ce7001e71071801c3c06d8018386a10e07b5 0x41db14baa4d862a04371d0a01079cc1c75001cf206fc860758818ea0619c1fa206fd81c3276906fa819e400b9513041c2d066f55fc38018ffae546416a306ce83881cf4078a03f729201a4cb53a040071b41ced544f01eae16d06fc41f2a441da5354173128069bc689dd019bf1ae17e1a914710021d0d41070e81a727aa067e01a3e076d81f7e4be069981e68074d86990a9cc681001cea071a85a81bee38a444945fc4e41eab481f27170069b1dc46ac5ec1bec075a81c2a0768869819bccadb87a0403b6e14106ee8706cc9e905f81f23074c3b6e1964106f9c0361d081cad874a041da7076bc1a3f17f0fdba48076ffa62810607ac17b069bc1e3f001df67631b6072880074ec1bb7075e494f3061fc1bb1070841bbd066d46074fd3e93e0321d020106ca836a5d201749320a041df2071d93e40153bc1bbd061ec7101bbb066c61d298ec14f4a95b51b053dc1bf75690669c0072e81cb7142129079ec182f07da81ef713f6fd069806073980072e01cb6128079e81bbb074e41bb906fe41ef6061dc1df7076ec1b2312d653c9dd419ad76ca95a044b9bec1d3a1772ba62c10690ca8638048a86b95b040072cc1cb0072c41ef10086547041bb3076d449c1bb5074cc1bf3077c41afd4ddbc4a41d35062ac32e15201076e1d95d981d380f7076d83e03e41964061c13ac19a665a07dd01e38))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) 0x1064d9ed41a3006ff991a707dede7c1c2207bec1f65070c81a2a1a2075f01b7a52306c0c1c2c12f6803fb2d417fa53407b854c41ff9001f6d074f01d391bd074e01dac07d8c6801f79070f0193471d070802901a28075e81b7852106a522062c41fb456e6c02950d411aa0dba548041c7a06e92946d42c1071d41c2f5c1b6d07ea41abd7b0068ac1bf9501f6406d841c3b076e41c25063dc1c29070f5fa1babfadd964131fb5fd5d0ad46c1742a51b04bb01e03729d201529a7cb63a041e320efa8d974a041f60076c7b69d9641daeb74a045a0369cca01077e018e10b2961b50b042a10aa58681001d2a075f41f6a070b4192534e06fc41d4b06d841ab117c063ac1bfd070c41eb107ab41fe907f8d4842bc0372108100dca42041deb0779c1bfd0ea0d873280436a1d20106cec1c2784a973a052d8007ce1ed869c506cec1f77075dc1bc1aab0709c18ff77e067e41be70cb9648045bc1bfe06cc81c2a07d8c3d43bc1bf40f70db9748043ddf89707a9693218a81001d200748c1ca306b17207b914d4187800a6530041fb2070881f3f581d72063e832e18e0100b8653041be43d5874a53b041aa5072fc1981d297bd074ac1d25a86c95b041a74067c2e1ba56c1069fc1dbfdceb87a05e8df94371d8e011bc00d76340435d8820106c0da76280435cc8201074bf6bae1e8106cc218ae42c1 (cond (Nat.blt j 29) 0x418250609c39c6ec7a4ef447f707bb8197606ea81c723bb001fb0381f41ca1077fc1c6b101efb0a0c50d81bb17b906ecced41cfb7839c1b231ee07d807fc193d071bc1ca3060b802a5d0816018251a20608c3946e479ceee9ee58a817f407bac197306e9c1c6f3b8001fad1fd0e407a06ec01b202c0321d101079d418b5687a87ec1c7d077ec1c67064e41c6b071fc182a060c01838572b65d28117e07991f9c6d002a108811b42331e222c001d78181e30063b402d94c010bf07506eac1afb1818b10b81f7064d41c670b9060d01bb9749510a041ef20a0a3136a4a81c4db53a0511b6002ec1c41ba706bdc2621487881f34071cc2f44ec2e8c901c71001fa3075bd10ba07006e981af65a407f8078436e99201064bc1c61060801fac07eb81f780719c0321d541068f01f37077a80372a1c100cb852041caa00edca5046c42f819402e1944106cf01b3800a8653041a3f070bd4c54c03d3b72a564107887ca62a045bc32a5ce010ca97480432a58e0107ad8025c84c106ddc182217ca92b51b05b07ba2136a4a81070d41e23001d3f0aa06006dd81ae6064801c32071881c6607dfc1db2064e8189ee418c1a34070981c2276306dc84068b85071f81e7e0a83208041b31a8cb63a05498cbdcdd906dc800a7741b7306b8d7b41879640074ec1f6f7ed1be701b7207eb81dae0a606b881c3e 0x1071a81fad2e4072b01a7698ba54a041ae3984b62b0403f2e501077adec81d3b07ddc3f2616013a6063d91d5ce81f227760124c1a019818418c1fa8064f48ec1c6b06aa50f002e544810b95108041c790fcb5180428ea06bb01ab20095215041ef90669cb06c0fcb8280419200658a0ae5468184b952a061ee54a8107cb41f6d0fc84280723654a81ed954390418e8063c818f1063cc18f50fc8728061ee5528172e068d81eec063941db800614990e68406ca4187000dcb81041abc069f03ec1ebe065f4197b076d81db4068d01aac067f8fc81df606aa81f68073a9d2d4ca8106488193a069f400cb065e000828290030768801500718c010506488010282b0050d9d00201e3100c076c80301db35b300b0a0b00308d9bf002c1a3a00a071ac0241c6c008073ac01c1dec00607e900141fa500407eb800c1962003061e0008196c001fe61f807da83c429c1bbd06cb5810e07ca4283f0d7079842288061ac1c7106c8c007ee424419c183707f941fab1bf22e078983bc1ca4001fb807690c07c8c28390ef0a506eec1b2b583f21d2010e7634072a01e26072a818350a0b002e18c0100b9632041d6e06dd01d3000cb8350459803f2e101733171078e843b83765bad6c1131001fb13c1f81ca2078801c6c141efc0a0c90dc1bb27ba06ed0ed81cfc7c3a01b241ef07d848801ca4060bc1824)) (cond (Nat.blt j 31) 0x432e5d601972ba1b04007d0b107ba01eb606ab81861062c41d60075a01f6c07f80196c46a4ac002841f02906076bc02e61581101eb407ab81aacb8da65a06e5758ec1061d81e6a06fd0007d0782b60ac06dd41ff607abc02e98881076a81aa6070981ea807b801da623236d9681c9db65a04455ac4032151817b807cad18419ea07eb57a828e300a610304c9c1e7606fd800a60a3f428fb07dbc1f396ba07edf176d92810658c1bf2071b1bd000700a207806db41fee00b6535057b996e98e8106fc41f6b6f1071a400a006b07154607a907062dc1d7e075f0032e99410fcb65804036d958106a9c02e5940106ad01972001ec1cd0071cc19f706a94197100a941b01b41941ec1fbb07ac01e7e38197026e501d6246f0c1faa07ea01fa0074c818f80a2d81d7a43a069b81da074b962a04197c06afc193b001a01901e41c7c201df6069b0307cd1d6e59281065b81afd064e41f25074ac006306907207706607ed41fb0071e86077d01a720fec878050bc1df1069841a69077dc18ac07ef315358ec142f4aa4a547042cdbe985a06a5d08241066d81936688e01972001c5c27c741b41c81c01ac606ac42869066d01b3307bdc1ef507c8c1af5063f018fe76585b974a0402ea140107ca402a615c10648418fa0649019230649c1925001901b5827806e079ac1ca7079c418a40fcba98041aac (cond (Nat.blt j 32) 0x10f20e50fa0eb0f30e60f007be41eff07cc41823061ff21f592c1c87d65b041af300cb872041fa8079d01de6068e419b50669032e14e0107ebc19a5066c49060813c5f9c02550881067c41b260608818210cb9428072ff69681b8da75a06e5358ec1275da7fe6b041fbf078eee3550a81060d000be0ba0ec0e70ee07bec19e6060dc1ef3061e1cc8287c0668c19a20c1875061bcbd56d01a73078e75d398ec1002f02e1cc0287a5b55ae002d82ecbd43a43903ac2ddfd1cbc287907ba01d243c1eee411077a1200cb765043079ac28e106fcc1a2c066a15901bab065dc32e1ce010a4b8de81f7a07e881ff606ae01de407c801ef607bb819a406785390bc0197e065f418705eb5b2003982e42cc2dcd381de53dfc41ee507484c07bac1efd781c630a3f428ef0779c1ae706b8c1ef1601de32c32e98e0118293c07e801f7a07fe3217592c1c5d964a041806c5dba4a07ae908641003882d43801a256247020a3f41fe747b359b5967062d0788400b34a0361d9eba6a041c2f077f5cbf136e8e81002bc2a42f02b82f82e41ebb073dc032e618100dc6410403195141076e0032d9581401db907af41ab5281db506ae41ee37e3060c41ee507bbc28242de0cb953805ac41e70431f6d96814c31d4ca01067e81969075a032150a016e1078c4197fa95421906552842c1069d59b01ca307ee41ea34ba 0x1007dc1cb8007d81aa300ffc7d662a15281007ccff5bf001e3061d801bdca5d63b0401bb3f9984d63b0401b90738001be7fa006f5d3258e81006ed53258e81006e56b401b8331007941cee006fc1a640078cfb41b25006f41a6c006ce15258ec100fa46fc1a3c006f8187b006f418e7006f01cfb00f95ec401af062d401b9064fc01ad062c801b00638c01af069a801ae075d801ae062c001ad060ec01ab06bb001a5068d001a6063a001a50639801a4076ac01ad078f001ac078f401ab078f801aa06bb401a47610069818f70069c1e3c006981e3d00696a6150a41005faa5d50a41005c81e70006801e7500ea45fdf9c017c76e005f41e76005b41e7b005ed59403a417a7f9005d01aaa005d97ac0175068b00174b65421904017206ae4016e07ae8016607cbc016206ab00164a65310904016d436005b0f90016b0eba9580401697ff004e5eb4007bb837218e010059432ea4a010058dedc0134066cc0161066e4012f00edb6104013000eda6304012b0629c013400da95204012700da8520401380ea004dc18ae00498032594810049c0361950100495af4013200c76540400fa00dc6460400f8072003dc036990c1001eaf27d001eae068a4007ac0c94033162f004901b000f100da6330400f700e65350400f546800283300a64150400a0cd5f800a0cc02988541002830063d000e4324)))) (cond (Nat.blt j 38) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x4296b0a4bc2aa90a9ec18ed07ed41a67601e6b4234700aae402e98c41063c049018f24764264250ae86c107ee49128103d81bc293d0c75428044911069e018a9132066c81de6068fd0a60a54c6810a5b400c8752804186d527431a04321482010a1cd49cc428100297b0a5d41de5065ef653a8ec10019a10a2b41b3b2a70a3ec2d81ff3070e440a6a401d508810ff0ebc5d974a0418650a4a47843b400a1e0287207ab86e4712d07fc018e2468070d81ff61780aaa0197e0a2802aea243c5edc6d029a20a5e818ffdbfea6a059e81fab0c1b3d0618c3b0187f1e20798e5cad86c1003b039df0a5d44842e06f01a30c7db95a059e254ad86c10049c29f71ef0a1d05d8227e069bc28f2071b02b45ac00a1cc287b1ee1621690780611631be1b534026d626008f9898026b6e5011d09a9cc80269761008f1e9c02660629c047026606390046f264265063e402640659c0263065a40262067c40238dcfea9a040236066ac023506ee4023c064a0022d06aec0225071e80224071ec0223071f002221610089e1f259681008941829008d01cb30088b73a59281007f01cb2007ec1cb3007e84dc01f906ca401f8168010da636e9281010d2636dd281010ca6369d281010c018bc007d21f259281007ca17259281007c1d7259281010a6632d52810109e631d52810109662e9d281007a0ef804221ad 0x42ab60fd0a58819b316f0ac9029ec12a0e90a5c03f828bc07be049048c49c29ac309dc02614981085f01c656019ab06d80007398283e0f90fb0ac90021cc9810a2e41ef57ae0087520049cd7bc28be0aac8293e066bc5ac394ba81caa0ac8029e80a6801ef80a2e828f01428f40a39068030074215041b3c0e00b312c16e0af075002ab00e30a5a83e019a695d742a041c6d1ec0a08c00738028380f50abf029e40a2e82aae0a4e819ab167120c8d942a041ef30a2d4380b941ca50658029670f5066a428b307ba419b5071a428210e51ea066e10dc1a390a4bc193706ce3276e92810bb127001cbd0a0d43c82af90a7843fc2b2d0aaac2f829372e30728c3a0282907bc428b3985b63b06616d92c106398296b066fc19e56be52d124005a42a3f0a2b81eea1f50a2d01a36068ec19ba17b1e70aaf818cc3828c1e81ca0072b029620a0b84c44d83bc3c02f03cc29347b106690296a00c85440429bd07ac403b65d4106d8528b23655281069cc613e064e03d8297b08197f067c969819f3062e81ff9064cc0137069d150ad86c117236d52811bfdbfe65a041ff50039c296e1610a8dc28a60a2b06bc3e418019b7068c83cddac00f00a5d419ec068ac3cc1b2a0b6c8da74a041b000a2bda90036e60810028a70a2841ebd1e8586e82aa70aac419ad068a44f028af0a2e4d0ff0fa0ae0abcc29b3) (cond (Nat.blt j 36) 0x10738c28f3073ac5906b4292507cbc1ef30b70b20e00a5ac307ebc2a2b00fecb2042a200a7d02b6416d0aca82901d3e72f069945f41ebe06ac85cc4a5acc1a7f072d01c6e006b47c87c47bc4d44c04b03e019fc0a7ec29710a5fc4dc19e212d1b006d9c1a3b06dc028390681ec067c02cc19ef0fc0ba75380429e813813a067b41b780aa067ac29a60f80028ef701f29073d428eb0a1b42ae312a0a20f60acc4296f0a5f429f92fb067801cbb0a184217c0c3e819bd1766290b10f50665610669419620028ee073d0286c0ab883d44a4296e2fa072e83fc28e807c902b32065ac297c0a107ca028ea1f1063064c029a40bf69ef42944f81faa0f1065800073cc286b0ab843d0297b061f04a02b2f0a7dc4d428ed0a5b4be41cb90fe066f81f270a3a428e707c8c28e317a065d0c00c9824043f260a010a6cc55d50a6842e950a010ca5428044c02b03d819f41a192a531a044c800a39c1ced0a19450aaec3b829751230a3841efd1220acac19640a3e57e1ed83066c41c790a0bc7e3175d0a810a6f819e3131064e019720e917a136001ceb0a18c3f84802b291c28bf07beded080a5946f0032150415f50a3902ab80eb2f0072c02b260a7b829a607bf828e00a3d8806d8c39c193a1341331781751fe07c002ab70ea0a5c43fc3f82b250a7b4296317e0719da066b41b620028e2073a02860 (cond (Nat.blt j 37) 0x51dc1930069940347f05a02b3d0a2ac28a5dceba6a041ce80a198400dc8440418a584cba3a041e7607f800243a459028a7074bc1a2f1be0a9a028a1065cc1ce50a1fc2aae07bfc3d01f2d47edc8ea6b041ce800eb96707ae7e9ac11f23a80a1d82af8142dc6ac9b81be61631790a6f829ae17775cb64a047ec1ab2dc7ea6b041cea0fdc758051ec0081f2613d0a2801d280e21b70a984287a065b13c81a281310a4a08882b320a8c02a240add02b3a23e061ec2b02836009f829330a485307cf41f210ee0e5071dc38029794490acc4287b0a1e4a0a0d41cf9073c41cbf0a6e4187406f9c2abe1780eb0ea1750a8846b469041390c2a2d0a88c5e5b9c1afe0e6071f41bbed85ea3b0401a30b006b981c600e40028fe401efe27b071d02f4293007ce83883ac29763860a1e01cf61c1be41750e81aa0075320041abd073b43982a35306dc1fb90a6d42bc2b2d0a0c429250acfc297f0a5f4021d0d810a8987c43a81bc2b02b41ae200edb55045f01ab00a7af1f550a81002aed1341200a6ec29790a69c19ea1351b81a6067a41a631650a18419ec067ac0169275282dc28f80a4a82b280a1c828700a0b01cf0073a01e0617c16008297a0a5e0398c901aa50fd005d84bc1abe071cc1ce9072e7613a8ec10759317610a816ed0a7b41df90760a6945a31761d281009c05071a4286b072c4286d 0x100eb75704282d075c418be0600c1f6f134127068f403ae9d4106a901b7f06fc4026e06aa4498187efeb61090400ad841bc4bda0a39c18c2bb10a9e4287d1760a7f46ac186c1222240abe81f670aab88f828bd068f46484a830a895d5318ec11006028e50610aebc2a770a1ec5d029fb1a91a60dc8738041b02e0494006b12b2200abd81f637c2bad0a9d560a1e43f81a393828e31720a7e469c18680acf65d6d92c1381f3e1fe0a7a88f82af90085433041bf8069cc5c821508201dce954a041a74069d41a7a63b00c97540419fc00dc980041f610a5ac1a7d0dc98280403b655c1d9ec75a0468c6881a72ec74209041a72386bf71ff9ac10a2a01a7a06a89200dc546040736060c8501d0fd0a2d510adfc2a670a1ac59029eb179060e88e87c82ae807cd41d63064d81a631650a7cc1a651425d50a0173475ba64a04032dd5010190f91ee0ab901f31342b7b0a98c28671600a79c28b153c53d074fc032e6081235174060d4193126f0eb1be1a0163060dc19660ee07cd01a70072a1ea9dcf73a9d28106ed802829b622a0ab942b780a98029f8583d87ac89c8b88941cf2dcea64a0522790acdc2b290a194286100dc744042b6607be01d3a2470ac98187f0a7892b8197f43f4a70e51a5dcfea6a041e7572b0a7ac2867069c2552d8ec1b54ea3b041a6fdceb95a0773fad6812800a1f81e7a))) (cond (Nat.blt j 41) (cond (Nat.blt j 39) 0x122c754cb3b041b2100dc754040490ac03725dc10aed079c2a6e241af806a983fb262011e700ec977042a740d1c81929c74e63b041d6b0a49402b90cba658047d82bfd0ab97add086410feb758041a1ab81be616e070e01aeb00b1f30afe82ae20aeb06fc2a66076d81d640a1c81a6e067069bc7e1a0fd98280428ff0759c00c907eb000c807eb400c2b390020acf800899c0105c400c2af10030a7bc01029ec0030adcc0082b74002ac1fc2bed0a8ac2ab527f081faf0a43b70a2e46c8007e0a8a89f82b390afb02ab40aa0750a48828b81b10a8e079840a3f028fa075e371fadac10a6bca075840365d0810029c1c81ac1f7b0a3fc1ec2be90aac428b51ae0a8d478f73a5d2812a3edc4219045948e82b3007df42b7745722c22b1ed00c5423041db61af0628c0371510134689f0a6a403b65dc1281f7e06ae9f137dcfe65a0428e92b200dc7460441e05a4068dadd398ec1dceba7a0418ab06ac1bd5ae01833001f41f710710aefc2aa7088b41aaf181bfc06ea800700aef82aa607ceb7f65b04cdceb74a041a31001e44e48b82b2407dc41b42bbb0aa8c78418781a4220741f6d0a3c428a71a00a89c6d42a3b0698c187513a12d06aaee9f996c106fdc1ba5001dc4dc8b02b2207dbc1ac2bb90aa846fc1876dce754a042b68dceb64a05907da428ed0a28c5f02a231b10a8dfad5086410e6 (cond (Nat.blt j 40) 0x11bf0af063e81aab07dbb25f996c1263143b250a01001b819c296b2360b0f42b250a9dc2bef22200e8744042aa81ad2f76c52aa0779019251c1ab00a588bd41e2c072bc3225063e41ae81af76a1bc2a00ab06e801ab30a006a9c1f6a06ac4980d6e90a9ba532d4e81001ac1a01a8190aa050a580bcc1e2a2aa2330b0e82b220a48829680afb0981fc06cc20aab88841ca76ec06c982d41b2923906ca0006a0afac7f82aa52332320b0e42b210a9dd08c58c6c000660680695c03b65cc10a0948c02c370abfc28ff0afa47f02aa32310a9d5084900feb6504988293c2ef078981ca90c8f1fb06bc20aaa85806b4022e0ab2ea06bf5ff000620647819403fae9410af947e02a7f22d063b81fef22c0b0cc2afb1a42ee063c01abf1a6277060b01ddda08ddcac36e50a01062941fe45f394ba63a0767add2810a988079d64188180e2280b0bc2af70af847d02a7b2ea437101fe1077cd7c01af30b65f11f506c94f0aa8c1d3d06bd41b3700cb54004293426207ab81dfe25f907dc6849c8183e0609c8c81c6b6bbc9ea74a0406d64342c03b2d9c10a4d429392240b0ac2af30aef45f0b989f4f247857b41b2106abcb1f10a9fc1c78064bc03b255410c1d7600cb636041b24107c81ab517c26e06be41c01c6606fd0064b8cc2210b0a02af00a4b88f01ea8c54e63b0421f017a06e06bdc1bf2071900 0x41b6706f0ff06606dac1a400a207f07807d2670aab02c202334380aee4800dc76504a202c6d0acd42ab91be32823606be4ac8ac4422c0e70a8c41ce0068e428271e006d8c212036262e681d7b62f47506198187d06d271072a8185be8007a07c0760a007d3272650b1b02b340aff86f41af82b1242aaa1c60c8ac3982a30072fc1a380a0986fcac019292352310aae099819270a0a020b310ae9b0bb27006adc007f07c07507ff49902aa90aff48c10d42bb60b1ac2b331bc06bdcac371f996c122906d803a429703251bd143902a2e0aad82ac1c3506ce970729c193562c0aa001e87a41e390a5dc9882c690acc42bfb22e0aad46e81abd7770b006b801bad2b70ad0b806afa50ad86c107dd996f5382a7a001ec1d81dc1e047429712600b19c2b2f0a4bc29750aa94037211410afe08ac2ab21b70adcca0a8a85f03807e01e2a381e2207fe02aba2fb0a2f81db098dc75a041aba06ae42d81abc22e06bc4794aa8007207407523d0b1902b2c0a4b02bf62290aac08f818ff082e49a81e6e06cc5fe86f41b30078a0c07fd82ab82b6072c400710740afd48a02aaf23d00d9744042a740d974280418fc23a0b1842b290ab846c8bf08a81aed065c8a988e419f806e941ff326c082a01b31070b01c7e001b81c48e42ae00afc86c48e01ba426b078c0bec8942aac23a063ec19f70b1802b282ae)) (cond (Nat.blt j 42) 0x10a0e02b2a009754504be01c20078e48d01a7f16627026e0b194037214010aaa81e340d8742804b917ac2af906af00371d1415e516e16b5e8002fd160389434ee80365d4810dc9758041e2d22e069e578829a732306ae1ea42bfc26627f16a0abec2aeb00dc756065d2e8ec1641ba9078b4a802aa30ac8460110bf0bd28f20ac8bb82bbf0a1981e6c975cb4b04286d0a3fc1b787a507ed41fb300dc9560419e297cb64a057841ba50ab95506e901e290abf42a7f85d974a0401c2dc6f40182d01b6a0085401c2d02c41aac0060b4077f40181e60006079940201fe80070a6cc01829b40050a6dc01029b80033390020b1a000b0ac9c88f82c790aad450ad8482f4077c41e250a9bc2a3d2fb061841def2fd23f0abb41ce608ab09fc1b6606d9400a70a90b0a88f42ae42721c300eba67047d819312f20788c2a3b077b442700b1dc2b3f1e806c8c19a82bd066a400a40a50a726f0aac82c2823b00d8744044077b42a6b2f72f92f007884183d23b0aba41ce20a8e41deb00ecb63042ae026e064bc2c740acf0cbc1a2906d80ae89e819a5068ac19a600eba6304192d1f200f0c2001ded2f00a8d41e2b002901f82801e82841fcd2690b1c02b380a4e02aae0b0888d50e82bbb2ca0e5d7712c12750f01e8078cd70a0842ae32362e1072f1c85b06ce83a43a02a330a0a41b65583b89ec2975477 (cond (Nat.blt j 43) 0x11b30042c1bfd0042029763ae9a81003341d400ce94015b07647b0055c36150a010040ab94014207fe0014e2660043003721c81002298940122124078123120381cd108a071181eb570296742b1a407fec1a2562b066b42b3f336067f1594012307506af0408006e201d8f10e0fe12244aa09d81eb30acf41b7d0a9acb88ce6586e82c156206a9c1d78530001bca07206d146076384803f01c41ab93753f12e226e1a05b862023e26a07fbc18a506fac29e117c17d17e17f1a80020710ff1a90020b0e8008d8000fc06e0870a2b46888e8dd4fc400f306a283dc1b03ec1b42bb4320072941e6e1028ac5fd00c8742041d6d1a22f92715ff3330fdc74804fb468cdcc00f606c0f70f40819c194706a0aebc2ce70aec4bf41ab907aa503ff178067b819ff069fd4801e670abac00c1b0fec010180bdc00c1b019e10037c19f40020ace00701a43bc19c1981903c01883c83b8185f0632f01c2bad0aea42cf12fa2f80b38419be007543504fa4fd4b9c1e3e5f333406ba41ab80b0b41ea2079882be327b7288641170754ca2b0419f6067dd3dc19f9067e82ae2ec7fa6b0763b1d6810018da0600ea0ec0e86d92ea2fd2e140b1cbb8bf82b3f0a0f4500dc9840403725d0106b894ac1e7b00ecba304292c16907f8019e15f00ac9000e07da543ac3a170e464b98be4af4c1cba82b2500dc545042b3a 0x400c20a106206ff800c289d12f))))))

theorem ok : empty (outer blk 44 700 45 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 44 700 45 CC8.ok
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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,true)],[(566,false),(3567,false)],[(566,false)],[(18,true)],[(3567,false)]]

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
  (cond (Nat.blt j 26) (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1002a803261cc1002a003261c410029802e61d410029002e61cc10028802e61c410028002a61d41001f802a61cc10049c0372d9c1004940372d8c101b00c98610406402e6184101700a98650405402a618c101500c97610404c02e5d841001840361d8c101f00d8761040740321d84101b00b87630406402e1d84101700a87630405402a1d841013780261d941011700261d8c10000003bc100fed550400e200dcb53040540261d5c10130098755040440261d4c10040087655040000000f04021d94c100a0098747040200261d1410060098743040100261cdc100000007c1009873304007f00d643504007d00c643504007b00b643504007900a643504007700a643304007500964350400730086435040071007643504006f006543704006d006543204006d00a642504006b00a642304006900654270400670065422040065006542004007100d632504006f00d632304006d00a632304006b00a632104006900963230400670065322040065006532004006600a432404006400a432004006200943240400600094320040780210c90101c00843200406801d0c90101800743220405801d0c801014440190c8810123c0190c8010100054324040380150c88100c0054320040000009f040372c4c1004006321504000000cf04018c84c10000002bc1004320204000000df0401084081 (cond (Nat.blt j 2) 0x1cb632090401aafedb1090401a8feda109040269dcba1090401a4fed9109040265dcb91090401a0fed6109040261dcb6109040177a98610904017afed510904023bdcb51090401ae9875109040237dcb31090400bdfb63109040228a6431090402390cb43280402370ca43280402350ba43280402330e943280402310d9432804022f0c9432804022d0a9432804022b0d843280402290c843280402270b843280402250a8432804022309843280402210e743280401ff0d743280401fd0c743280401fb0b743280401f90a743280401f709743280401f508743280401f30b543280401f10a543280401ef09543280401ed08543280401eb07543280401e90a432080401e709432080401e508432080401e307432080401e105432080401e20c921080401e00c821080401be09821080401bc0c721080401ba0b721080401b808721080401b609521080401b408521080401b20b421080401b00a421080401ae09421080401ac08421080401aa07421080401a80542108040105c8019085c100317b00217c006885fc10c84201002c803fb7141002c003fb6dc1002b803fb6d41005bc03b72d41005b40372e9c1005ac0372e941005a40372e8c10059c0372e5c1005940372e5410058c0372e4c1005840372e1c1004fc0372e141004f40372e0c1004ec0372dcc1002b803661cc1002b003661c41 0x402f0d9872190402eea9872190402202b4fed62190401feedb62190401fc373dcb62190401fafda62190401f8eda62190401f6dca62190401f4fba62190401f2dba62190401f0cba62190401eedb962190401ecba962190401ea2ab2b6987621904033fdcb52190402b29874219040332ec64219040330db6421904032eda642190401bf272fed32190401bd333dcb32190401bbdca32190401b9dba32190401b7db932190401b5a9732190401b332efd632190401b132ced632190401af32afc632190401ad328dc632190401ab326fb632190401a9324db632190401a7322cb632190401a5320fa632190401a32feea632190401a12fcda6321904017f2faca6321904017d2f8ba6321904017b2f6d9632190401792f4b9632190401772f2a963219040089b801742ef2229863219040089b401712ec231876321904016ffe5321904016dfd5321904016bed53219040169fb53219040167db53219040165ba53219040163f953219040161d95321904013fc95321904013db95321904013ba953219040139f653219040137d653219040135a6532190402a91e6fedcb090401e4fedb9090402a5dcba9090401e0fedb6090401befeda60904027fdcba6090401e71f2a9876090401b8fedb5090401b6fed95090401e11ec98765090401eaa9874090401b0fed6209040276fb63209040274)) (cond (Nat.blt j 4) 0x100fccffbfa61da4100fc4ff3f661da4100fbcfebb661da4100fb4fe3b261da4100facfdb7261da4100fa4fd3ae61da4100f9cfcb6e61da4100f94fc32e61da4100f8cfbbea61da4100f84fb3aa61da4100efcfab6a61da4100ef4fa32a61da4100eecf9aea61da41011bceb3fb72d64100eabfb6e564100ea3fb6a5641011a772ea564100e93fb71964100e8bfb6d964100e83fb69964100dfbfb659641010ff72e5964100debfb619641010ef72e1964100ddbfb5d9641010df72dd964100dbff65d964100db7ee5d964100dafae5d964100da76e5d964100d9eea5d964100dd7b21d964100dcf721d964100dc76e1d964100dbf2a1d964100db6ea1d964100dacddbe61d964100da4dd3a61d964100d9cdcb661d964100d94dc3261d964100d8cdbae61d964100fdccd3fb72d24100daaa61d524100cc3fb59524100d9aa61d4e4100cb3fb690e4100fb772e90e4100d82a61d0e4100c9bfb550e4100cf2a61d0a4100fa8c8bfb58ca4100f8cc83fb72c64100bfbfb6e864100bf3fb6e464100bebfb6d864100be3fb69864100ee772e9864100c84cb2a61d864100bcbfb6d464100bc3fb69464100bbbfb65464100ebf72e5464100babfb59464100bd4c8261d94641008bcb9bfb59064100b93fb6cc64100b8bfb64c64100be2a61cc64100afbfb54c64100af3fb6c864100aebfb688641 (cond (Nat.blt j 5) 0x10178dd650ca810118d6f98cb686c1016df2f698681010fa98b2c6c1010f68cb2c6c1010edccb2c6c1010e56d18cb2c6c10169190ae86c1010d56c18cae86c10168190ae46c1010c56b18cae46c1010bd4cae46c1010b5ccad86c1010ad4cad86c1015d990ad46c10109d6898cad46c101094cadd46810108d5f98caa46c1013b261e986c100ffe4ca986c100ff60ca986c100fedcca986c100fe54ca986c100fdccaa1868100fd4ca9d868100fccca9d4681012c52f21da546c1012ea1ca546c100fb11ee18a546c1014e190a546c100fa60ca546c100f9dcca546c100f955818ca546c100f8d4ca546c100f84ca1d468100efd4c9d86c1014e18cb2c2c1014d98cae42c1014d18cad42c1014c98cac42c1014da1ec842810148190a842c1014b18ca842c1014c262884281014b952884281010e6186542c1014918ca442c1014a1d24842810149952484281013b90c5942c1013f0c9944281013d50cbfb72ea41013cd0c3fb72e641010bbfb6ea641013bd0b3fb72da41010abfb6e9a41013aff72e9a410109bfb6e1a4101093fb6a1a410139772ea1a4101083fb71da4100ffbfb6dda4100ff3fb69da41012f772e9da4100fd4fe3fb65da4100fcffb25da4100fc52df72e5da4100ffcfcbfb61da4100ff52cf72e1da4100feff6a1da4100fe772a1da4100fdfeea1da4100fd76ea1da41 0x1018c3b6fd96c1018bbb6bd96c1018b3b5fd96c1018abb7ed9681018d61db6d6c101ba72e3656c101b9f2df656c101b972db656c1018b61db656c101b872eb596c101aff2e7596c101af72e3596c101aef2df596c101ae72f6a568101adf2f66168101ad72f69d68101acf2f65d68101ac72f69968101abf2f659681017de1db2d6c1017d61db256c1017fa61ee96c1017c61dae96c1017be1dae56c1017b61daa56c1017da61e996c1019ff2eb592c1019f72e7592c1019ef2e3592c1019e72f6a1281019df2f661281019d72f69d281019cf2f65d281019c72f61d281019bf2f65928100e8d9b72f619281019af2f69528100dfe9ee19281016f261e992c1016ea61e952c10198f2eb58ec1019872e358ec1018ff2df58ec1016ca61f58ec1018ef2d758ec1018bad9358ec1018b299358ec100db18d72f618e8100daaeb618e8100da2d3618e8100d9a93218e8100d91d3218e8101882992d8ec100d82a6e18e8100cfa92e18e8100cf1d2e18e8100cf692dd8e81015da61e98ec100cd9d2a18e81015ca1d258ec1015c21d254ec1017e72e768ac1017df2d358ac1015aa61ed8ac100ace92dd8a810159a61e98ac10159261e8cac1017d66290ca81017ce5690ca81017c61690ca81017be1290ca81014ea1d258ac1014e21d254ac1014da1e550a81014d21e54ca81017954ca1e50ca81))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x156f0000001fc11a13bb014e5ae0032a6041000003f05da509372a196416c2ea18e0101cebb73eeac101ce3b73ee6c101cdbb6bee6c101cd3b73ea6c101ccbb6fea6c101cc3b7eea68101cbbb73e62c101cb3b6fe62c101cabb6be62c101ca3b7eea28101c9bb7f2628101c93b7ee628101f972eb662c101f8f2f6e628101bfbb73edec101bf3b7ee1e8101cca63b71e8101cc263b6de8101cba63b69e8101cb2e6365ec101caa63729e8101ca2636e9e8101ec72f6a1e8101c92632e9e8101b9fa5ff5ac101b9725ff5ac101bcdbfa61ff5ac101b93b6bf1ac101b8bb73edac101b83b6bedac101afbb5fedac101af3b73e9ac101aebb6fe9ac101ae3b67e9ac101adbb5fe9ac101ac765fe9ac101abee5fe9ac101af5ba261fe9ac101aaf25fb5ac101ae721fb5ac101addb8a61fb5ac101ad721fa9ac101a8e5fb69a8101ac61fb69a8101abdaea61f71ac1019f725f6dac101aaf21f6dac101aa5ad261f6dac101cf72eb69ac101cef2e769ac101ce72e369ac101cdf2df69ac1019bf25f69ac1019b6e5f69ac1019ef21f69ac1019e6e1f69ac1019dda8a61f69ac1019d6e1f65ac10198e5f6e9a81019c61f6e9a81019bd9ea61f2dac1019b59e261f29ac1018ee5f2e9a81019a61f2e9a810199e1f2e5a81019959c261ee9ac10198d9ba61e9dac1018d3b6bed6c1018cbb6fe56c1 (cond (Nat.blt j 8) 0x7b65442411f4012ec2b02d00854ba3b05d5298ec109854280662e9d68101e94182c073060d81d48bc21d50a01975a64b04b00b985204fda616992c100b975405b981f01e8000a9847041b0182f5b206e2284380fcba98046bcfad0cd3c41ef59508641f654219042e9d52011e4203f2e620100b9802072fb6a68137d4e75251b11e50a986c12a823600b9420043f2d0a010068d3972ebb5ac1542a61b0610a986c157400ba5420662e952810098424043f2d520167c6e423c84ba53a060ad4c681326753a61b0421d4ca0101dcd69557f80096535047887803d96576014bd695699448e3503dcc4ef5cacfbc1b819de941981c137f6008654504190b57800da765045844dc4d46f44f46e46dc02dd890100b76540402e195015e0b5c874a05aec2dd4ca0167e4f0478a98543905c502e150a016e0a7542190406ee0fecb8804ec43fb2de010fecba8043fb2e6016fc3e07d70615802e1d1016610fecb5804fa8698000017c17e44a75e13a70fecb48048f002994d41984a63b042e1cc6011b900c984206d72612811e100732110402e1d4810b87548043fb212016694b900b97560655298ec10b87208042e550a01007620005509d86c16a7237b4c872a056e82f805644654611e56ad6394f5143d405615645630ca863805dc801d94d413f215f9c02dd91010ca8748041d98d08b2a1b656c1 0x156752fdb95109044476005a55a4ba41f36ea5464101ea4590a070749320a04b63ca4cb93a0400628059c2b9056e614d802e5d081062c5fd5858dadd2e58e8100b87420402e1d0015245fe06053c2dd0a546c17e17bd1d4fc4f02a1d0201067749510a0518c3fb29201722a4cb92a06e4b546c10018750a31391c02ea10811e12a58a810018720a0009653704cf44d42a1d0a01061a94d03faea201eba965907ae9d964174a963a042e9d0a0100186a66a7b86691315380feb988053fdefc3b6e620112700653120418ec000004f0418b512a5205a26b60740be063f418fb77276073c7340a9732805eb50d4039d9101061f210a546c176edb5a04fa832e10a0166b0cb83280418c036e58c14e7b9edb6a06e5bb56c14e30cb9728057a8183e53a5a26e663e00db5130574fb3650ad46c16a1f2e5281a7cb94a043fb21e010feca780723b65281caedb8a05be832a10a01a84b53b0612a58e81236ea596410018be4432e4ca01b94e53b06e4f546c16ee336ba9d54b05d943b6ea201729431a06a1ed92c13f60a8720805ca4c4281003fae1e010cb872806e3b6528132c942d51b06e5354ec10cb94280407fe06194c0e200ba963061ee5928184b963a061ea592810edb87805b8ee3658e81a8b964a051f432ea1e01cbaed9b0407f40097653051e418222a7bad963a051f0dfb2fb61e81)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x10cb74080432dd0a010f1a8cb74a042b1fb44a56ac32e5d2014ec0a80aa06191eb02b02b4006485c8418710cb763806ddb656c15e95eb12d064b878c5dd6ad700cb8770418e452a5a463476c1224aa4a247e0b3b7d963a05f0cb73180432dcca010691ac4a547d3c78032e9d2011938029d84201327610a076e9d96417fd1e92e5ce81010ae18681060da92e18a81a4c872a043b6e920107abad973a07b2a196410cba328051a0000cba860432a1ca011ae0018ea6e76e66e91b15b80a25a00a53d6d16d98983e018f91ae061805881b018fc695db2fb6628100b86320402e191013a53a956d0feb63804197b7f27bc00ecb6704182d4b500a764404d899c0029d94c10feba78043b6e9e0114192800a963004ce1ddad3658e813402e1088107c0ef14af062dc8068c92006b96ba1a45f94ad0780086540056a018eb1a04684a4603b7aea44241ba6d95b04af0ae10a032e98e0100cb64605be85f5db85d832a15201179851a90b043b6a1e0142b851a054e03b6d0a01b4da63a0406ae17857f0695674c182706a5ed0638061419346a743d66b3430b92f35e900b953504b4a07bc38df0026b142b1796e3b65a810018ad6aa0cb8638045cd5e8191588e060881957a02e818bb70d14de1ee11f072ee0b40a9b86d95b06e1bb56c100d951305ccc0062a040b6615d8185791e88c2dd2e54e81 0x47c87dc7b46b6e76952813a0008f16f45883b6e52013a62dd4a8194b752a041872062e818ea82b751a050a1d46817c59018c06b37ed22200a5320066294ca810b4062d432e60a01ba3d61b060a94c681753d61b054c5d82c1188da62dd5281bad754a0426108201190a8c4281006c002950801543761b0432e90a0182a431a06e9358ec10018a55797b795da73a04029d0c41731a60b059994a1cc68152b731a064adcc681428731a060adcc6810cb8528043b6d4a01061dc49c3b6e0a01b85da4b06e1758ec100c982406e1358ec10619002614c01009843406d5358ec198cb54a040064f5ce818b31b522416b7ad6273d7b45bc19351c2c802e9d8c10745e2159c93a12f019a30b76108052dcecc0194400106d7f016707c06a0a842e42b761a04187b01cd5ce05a8032e9d015e700b76340402e9ccc100a7630041f17f8192c0a906c67006584196333833416400ba753056f4eb5fa4fa428437e142b751a052c0187406542613f0620148429944201060d81dcfd0180072f1f65fd0e75e5062943a07b819b466b4002dd94c10650608831107e473e3fa3855ee370082a99982a4d0ac4fe00192d72d72a060847b019b23818a30edb74804e73c3f85fa0e45e200cb74405f84b0cb8748057a83fadd201b76ed5b043844d87b12d021e61e9064917b07ac2e82ec2f02f4f012cc3b6e1201) (cond (Nat.blt j 12) 0x4036e5541cbeda5a0448832d50a0101d89988f4021cc4201a73cb1b04006ac87d9abc3b72a601ca7d63b0729758ec10ca5428066329d6815f276e96813b9a54b63b05ff000edba98047aee9f58ec126800186e6286345e400dca70069f718e81a7cb63a04dbc18bf00197a065e0197b06a8c79c0298854106a900299494147026373a00a641504994192b0b500a6315048f4fd98c0db0da0186ec9da75a066369d6817ec7e800d984405d52d8ec1754c63b04ac0210c42010b51d2aa632dd6810edc988057e1891532d8e8100dc7540437150a010048402e9cc41140098532804261442011800668d60e12292be066fdfc4a841a6426e00b96540419e43a67e65fc23200b98510418f722a228b9da75a046b400ba8528042ae14e986c185b731a0418828c0a74d63b069d758ec100a7540048bc32e952015f5001936087540804015040412a400875400432e152010875108049bc019505c16fe3f073400da623051ac196f068c18e4036e9c41cbeda7a04369d520106099300a7513045e03b6e4e015dbc819002ea4c81062a42610420152e00953260418f7752a61b055063f8817a0b5077428531a048b48ba52dd4e8153006382e3694e81532610b045dc183a328510a06e17586c10212dd4e8184ba73a0612dcc68122406309531080405f82380cb98480402a61141984a62b0418f1 0x1603c01ab30095324041a20593b01aa27207f436e07e4ea06cba5d63b043b2ea6010cba8480419c1c25294ca8116084a532a043b69ce01068884fc036e9dc1377b75d63b0458832dd5201139163cb7ed6b05509842c1064f40062e0183e06cfc1c4dfc1a766f406cf4a1a506becbd019ba7e83644fe102e950a017a62950a814bc067a9c1600018b5060ec1b3c06e37c069c46881b3a3614fb32a975a63b043a54ca0100e9754050c0036e99c1061e41a2b00edca50403594d410b95328052d83254ca010d95328041aef2e8066b8029d4d414790690785432e254ba73a041a41b01ac06b3fdba76905100cba54042a03fb2620106800dc9570459f15358ec1ecfdb5a043b150a010018272ba06be08f11bdec41a3f06be9a6c369cca010ba732806629cca816a66a8066c83b660a01425061941ea636dd6816a206b6b80cba8280449402950901dba521905798cba5a0727b696810ec98280400678c19e1067901aec23006b06bb81b12ecab81b4ac41977754d63b041b4aa41a302ae00c9754041b362e853946100a753104a67a0670da75280528d53698e815a0752cb1b0510ed54280552e98e8100ed75404036e984100dba6304ec01a2c40183006c66e06e06d01fbc1ae02246bd06b8801d94941000006f041aa400d6545051b83b69d60120c2ce5403b6e941389ed2a54d63b043b2e6201)))) (cond (Nat.blt j 19) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x4794006ddc3ba5d64b041d1f06d880062f81bbd0aa0ab56006efc3c4ffcf8833ad57e576a654219046ac1a7d0710018bc0f3073069c98f81a7006eec2a02a54f8254c82010a30a906ef03b8ff148c186534e3c1b5dfd4846b818b3305a05a459cfbc1a7b069e46ae52e94a8100a521304673d5b706184daa52e9ca8194ba32a04fa72d61b04ca9842814a9066cc006aa01fc5908d43b03f82e1529cca81788d9dcc2d818cb94cba2a0529ae8b586c1066bc00e70075431041bae07b07c53100975310432e5ce017d3cc18a50750097533041d41e82d01aa0077063069898b83890d130eda74805d5298ac100e9854049186a5d068069a4dbff6e98641060c02ac48c1f403725d41ecfdb7a0550ec75480403cc39d9029c021d08014c182b6f9742a61b0458cf0698114c0062841a7506c0b8601a3706e801b41b948c02614cc106806e06e842ccf853a01ab63a400a654104029950c157a0eda648054f419f10639cdb25d298ec10631f50a4065444b1c80e4e232d36506091bc8193e12a13d753a60b0508f27b69e810e984280403a611010fe9848043b261201428530a07a7f71e817340e94208071d758ec10edc94806531d4a8100186f06db9b713c41b700a23b04b77f90a82a213d00db975061254ca81301a2d3a10f93449c0061b0cec1b6d07f3ad7380eda948041b6a06ab418bf33c (cond (Nat.blt j 15) 0x1001935070d85a11d83f42a83f94b58fd8bc1aa9060843ac1823176070d01b77066a50984886e81b7d0ec06badadc1ae907b123062fc5a41d81b2d17e61ed54dd38c1b3b065dc19f30648418b9a75b63b069cad86c12dd52d8ac146606e06bc03c9db75a043840070de53294a8194ca72a06532dce81a52b61b045b9ccad82c10dba548041e0007c06ef41b617bb3836dd52010ca7548041a6d00b753505d4ad86c1753b61b0459a529d4a8198a752a047b81ae006ac1cc6d82c182a731a048c4480da2a12d8ec10018fe0ec07312606bd81bff13143f7ea401bfd06d8019723ef441b640647ec062a170ed9848043ec2c47dc1abd43198a754a046a803b69d010710ed754804713b13d105d43f663295281ba542190404f5c9dba7a041938a74b63b040066b1d99dc9c880371d48175dc63a05d72d8e814ad067840063c01bef06fc448d0c41b3206590f842f45d41b38124384e5dc1ef003b6a5010bd00c9654041b3450ef4e8418418c1ba20ed9738043d5494193b37c2002950d4112413300eda5404036d8cc1066f019ba6fe0f74ec4e852600fb7650419bd0ed98580439858d1a01c270fa0e554dc73a059dc07b412a0ab0e44e8064a04f43972b6dd68100c985404495481cd800638c1be20af56307a069e41be40f6424061b41afb77910036e94c10e407a0e200da651046ed6841a6f 0x13ee3f4063e7f6e596413f6068fbb3f6e281062e4ff8bdf2bb66281feb965904d9cffdced0801af700c86440723ae5281c86ed5b050bfb54c82410018f63644a4ecfd98a0418bdfd95109043b65d2013af001a25144060b81c2006fd836e18e0100ba966053f878018ec001a2500dba6404192e00ba61304197500ba6230418a400ba653041a6500dba660419f0067a1af01b7e64bcd39c6e92a81bea06ef818726a06e66666f60dba9380436ea520100ba976041c6a00ba8610418340b406bd81b3676e463972b61b05fe42b49843b650a010ed9728041b3506ea4182b4402e1d401852b61b0593001d50dc146b42f068b9cf150ad86c15e994db53a041bf906bf01ab4c9db54a047d0ad81abf84db53a043b610a0126e43e751b60b044c03b6a1201a85b61b06a36d4e81239740067b018f606e061b852bf4b3068c19e819b47c1b41bc1a8329d4a0107023d1e81b306bfc1c41aed072a85b64b045c00067a41b250db76380402dd84c106dcc32dd4e010650a87784a01b013a0b27079c7987b8ff00261498106be4a06b965729d28195cb74a046ac02dd0d41743b61b04150c42010662740670ca8528043b6a0a01a8db75a0402f10095435045e402150c41854b63b0615298ec10954208041cc9c032ea160116926a79536dce8154db83a05a3a2832b60b050a0c42810ca832806a0ed86c1)) (cond (Nat.blt j 17) 0x436e1d2014abcadb87a041ce00ca763804fa51a4182d46b06f84031d890176cba5a041ab52159d1dc4065b61ea58e8100ba9650418c1a7b5a30600b707006db4190194192b7f1066067068001aa606a8c1cb5065b15f82809064a15941d2b065d12c7eea196414af56f0edc878041b41b6a12c47306be81aacdb53209041a41a968cfbc2cd9cc1ac0069f81970072c5956a063f002a1910184b953a041b6a001a7c239072b8196557707900b865304192000865370436e14e01061c81bfa066e0186c065aaea544241009510505af9294a5380da863805057300edb95041ab8066801ae6060ba146e42c17b5ca8d95b072b6d928142a851a041b2c0eda42806936d8e81001a716b5066b41861530073d81ca0a86b95b06e54c8241fb951090402e544c10da953804c53a4cee000699c895ab41939071e818ed063972b6e6281101b3006cb9300d86440403b72001063c800719d0d402ea59c1068e888019a2060d91d018bc43623eea59641064a55841d613698e8184db63a0418e77ad0eda98807b6d44241a96db5b040068fc1a3c42d4fd4fe073919fc1a6b064b41c6e00ba8720432a1c2017f9066943950b01ab306996d4f6cac100fb96506a1b6d6c153a3a606a62a84da53a040068d09c8db64a0721b6d6c177e065a00070d41a35068c47bd3d01cba063fc19234630719018ab42c (cond (Nat.blt j 18) 0x50f81a3d070b418f1a7cb64a069db2d6c10619c1bab001aa4071b41afb2b82b700652120402548541062a018f2071e81d2b5ba0630d49d6f4032a1c81077074bdffd7941c630784b9780073e81af72b45b8073d818a6061dca7659041879074a019bf5f10f307c065ec1cbb066cd49dcf402ea54c100ba9550419710674819b5731073f0196f06d8c1a2900edc84043b721201060fc02e944c10ed8638041d3484cb63a041ce407e87cb64a041da206fec197f06ea41beb070dc281d36d8e810ed7428051d5d0a946c10ca97480436a5d201dca96590419670791e742a961a069f6d8e81961b50b04329cca013f000193c062f0a8019aa0dba8480402a61081061c0197e287075d52881c2c1212a5ce810c8732804186c001ce106af89ec19a5073c019a75b90bb0640658d3bda069941f56f5f8c3b61d2016bc87db63a0419f1060a4006aec9e01ced066916d82e018419600709029c3b210a010c8420804a076a40072ec9d53a58216954077001cba2744e8064c0372a62010edca88040372a1010dca87804192e6f0a96cb5b043721ce0134006ac09b41ce2065e56ac2b56066855060fc56f5064b436e612010690db9638051bd5bc19c02a194c1001caf06abc1a3506ab09a55b81d3444183d060d4183b072f819755a70a9481931070e418a5070b419eb061fc196b4bd0649436e1ce01 0x4006da01aef068d58a98b802a1d08100a76400432e99201068b01aa2075cc1d750ba4ea63e43b0c1a7c76a4680a7510d819f042f76606fd1fe03b2cca01062c40068b8f2c295da000758c1b63541c2d4f4070f4bf58881de8068c55c418ef063c544e94fc067ed18819eb56943e0688d0e830ed9538049001d61068bd3e819f94e34364600638418ed56f065b419e77b506fdd28d2bd0a50ae54681067c11803b2dd201fecb959040068ad3d819f5069e4707e761069cc4067f5dfc1a754b80f1fdb951904bed0ec192c4ba12afecb519044775001a265fb5ff4eb068901a76075a42b90c41ce0067991c819f80ecba48043b21d2017f812d070f81928001d3706cd01abd068841a735650759803b6610100edb84041967066fc19bb069ac19f57ab00db863052e01bea46d4294764364a20cb7628050ad946813fb7340ecb63804006cb4ba81d3f067d98a04a82cc19b2067f931429002a1d1014e077106fe52d419a90db9748041f419e24ec62e0a84208044f41b81dfa0eb729063941b79001d2c06ca41b2c06cac1b285eb0096530041d3a067c588c4942b819ad073b41cb5076c019f7539074fdfd53a41c3706ff53ac031d91010a900c76530490edca78041b66066817f819a8062f2a1b2d6c10dc8428042981bf084cb53a0613258e8184dc63a041b2b133c96fb5b05880006c801bf7))) (cond (Nat.blt j 22) (cond (Nat.blt j 20) 0x1071b436a10a01071d01ca0072d81a745b8076e41d70068c8036e594156b068d41b71068bd5a45e055aab84d53b055c15c4036ea1c11731240ebc84d53b04006e941ba4076941a735b3068b4d901c79665478664078a81bab06ea47b96fd5b042902cd5bc3a3b3ee6281001da206e881ba106df81a6e66700cba82041c7566147406af41cad065c41a39071dd9801e26069bc1bf15af076c04856ad9a41a2907a36056a5660a1db94219072dbb56c1078b81ba5070a55c96815d018a9072e55e55dd5e8196d001d7e06df81b7b06de8ce01a6c53763d0788d6b01dad067d18f12d02903b2a1e0156b0629c456cdba8659056981c6216916decfdbaa055950fc5b85ac1ba116d57c001d7a06dd8cd16a01da95a513d067e168a12a54e81071852cee36592810689019fe0ecb8780568c0075d81b7608cc18d41dfb06ac96901a3a068e1ee81bac061881ca2065983f01e418fc56d57d56700cbc1c6f181d6f068e41a376387b90feea546410d9c1dc02d40075cccb568418ff07656a47d56447a52800cb1ed93baa56d46c106a8c032a068e81a3e06ab18c4e201a307b206aa0490206a99b0b176c06a894a54068a13ad506da11bc196073a4ee644f80068d41a3d06aac1d7e00db95304036e5581771124075c82b9e9d9b419f70dc8748043fc037218c1661064ec3b729201071c01822 (cond (Nat.blt j 21) 0x15bd001bee06fc01abf06cb41e205aa6f51a8566174069cc1db31818bd0db9538041cfc073803c019e000d7644043a06881c2d6bb951cb0b05db725681001bec06fa41b7206ae9bc1585aac1e71077ec1c2006fe8182e76db95a04b0ed762805bc8006fa41d3706f981e7c3a306ad5ab81a5aa168d90095311041d01b72079b41aae077dd2062d0021d0cc106fec1bf906fdc1bf5060a45e0182300a8634042a0c8201532910b04806c981c6400db91304192511aeded46f5d36d4e81b86f95b043cdba407e4077bc1d385e813d536b84d93b0460628548818794bc1d2a18dc3b2d0a011c183810006ee9f841d3d06a9c1dec0a816600edc95043a97904e761be56c1531c86d95b054bc18744f20ec7428058c7b3f61e81001bb706ed81bb406ecc1d3737106a8d9f171d9d81e3c06a841af3077981ce3072b41ca90669d3d02b94cb725442414f4a76b95b05db2e5681165a76c95b0460669c02a18c811320ab4fa071f04d13c93e41be206ba04cd3a95c80076c41bb106ec1c741de536b670078d81a7b069f41a7f5bf064f4193f0a2064dd5bc187b074a55a81ca7071fd5b95c01bbb519d90071ec02a1088143d169ee592815b54ef0ecba78055baeb6592814e5068cc0076b01bab06eb1807780d997064c81938061d81f41d24069e95959ac1e31064e95a81c7a56956b06ed8f2c02a61041 0x612e5ce81078f568c6c41d7006bd98f019ba066e18d02a1cca0106ad47e82941baf52c06fd419f75b5143d803b261811fa5b5a4c962a056d725bb56c15b5072d003e306bdcfa17881da1181d6f06b9e1f2d8e811340aa84cb92a041cb15b2001e26070983075b81ebb3e06e507aac1c36063c81d6807abc1af006bc98d01e3506ac818e653609bac1ae80ee0bf53e52d06ab01b3c530066c819a6066898d54e406e653a6e8001c210708cef81e331a806bc81b600af0742db8832a14e0116e0a7201d2f073dc1cf5067cc695b8c3e86a4025440c15bb4f576ca95a0772a4424157b065b818621b106d62862b072881c62064f95ac306cd87dd8b3b2bf66c1677001bfb16f6e0060815d15a8032d910157206a841cb37fb56c56a56b001bfc06fe429c31226ba0a806e98ed9aec1ea1078ac18e8070c01c2c070a8183e1ad1836ea1e01067c4006fe81bf706a0a606e901e2e3b46b9079fc1ae006b981e296bf07a2921818e6070b81c2c070a81c28060f06ac18367818e20a742080610a442c1071e16064e826f07ea1f25d812a72001fec1e26075bd7fc5d15b5e062e418b14f400b742205e4bf66e65f061c1c001bf106fd0ebc1ae16ba0a106514dca842190402a190010ae075cc1abd06cbc1cff073a41ce50678d4c03a95b9e5317c18418019819e70ec17553353a06ca47a878bb2ff66c1)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x51a58cc3fb2a6016b53e9061941d7b07184193b2ff5ac13b70ecb548041aa106dc4032e9541cbafd6b041ba354ba53a05aacfac02e95001067adaa019e93e16e86ace9fcb5a04dadaf8e8a125cca81076dc00c1eb700509b9803c1c68010076e52a803c1c686e500e07ae00341ebf00d060dc0301ab600b06adc0281ab800906ae40201b74007072b40181dfe005077fc0101e28003078a4009ba0009c90009c80006f841daa3f53f413f601da328306bfc1afd061fc4faea5486410e70e9064f9cd8183617b001c3620fcc1e6806bfdcc48cc6f01abb077ec1a2f581d7b07b881da107bb81b277c306e06495be87c020f01018f10668c1b6b078f889018731b6001afe06ac1cb818720ed001bbd070d063f1079981afd72f2311ba06ae41df9068b41db5501d7907b801d7f07bb01ab106cfc18791e8065dc18ffa4cb63a054f4288329d8a011aa0ec068a5cae1b2e56810dc863804006ee0f075d01ebb075e81ee73ec06c801e615eb0830e5061d18e96a018f4063c949d4d04813ed9903e80381d7907b98fac1e2b06bd41af36f45ad0bf001c303ea341d7807b95bbc1eb50718018fc2d49c187206bc01afe5e906ba01b6c081b681e45ab0f53ef52f068816b83d87f8186a0f9001e2f070b01c2f3e9301d7707b91bb81eb4070fc18fb294981aef6f05fc5b606bf57a01ae7075d41ee052a 0x1002c02d41c36076c81801881b223e007252a430a054a8c4281437610a055dc1d79002b82ac2c02cc2e82b02e0037290c100ca946041c41c81cc1bea072a01f6f07db41cb2072c003b6a58107dc81f70067a41ca3074061ac03f699414e73fb078a81d41d8193600c9744052f81ddd910fd0f01cb70ba0718c1e10b81e41af906fa4d00edb9005a9c6dca4219041e37078cc1fac854b62b055883a6152013fb72206095c803a5d52010018b50eba4280662e90a81ebafd6b043fa60a0100feb9404007e0a70798c1b2ddc97219052841af2cbfda9a0552e5ca816f8001c01ed29b2b65928115fa4c953a05b07ce81c7b00cb957041b2600db967041c6d47a0728c18429818c190007607e0720780a04a107d8d5b0029d0cc100a8431041d72066c819b6077e802e9d10100ca744072b69d281076841de900c98220729f6dac106aed5860b2d4681575071e8552400b53110434a02aa06fc4036d8c010019c1d41b41b10c5d82c152006ae0fb4187000dba75076dd0c64100b754006632dd2812b5764dba7549054d4fc01a3b0769c1c6906f9cfc8dc52c4261482010cba5280614ed86c100a7522041d2b527610a04069f0670696c03290d41ca4db3b0729358ec1070d81efd07bec1c60070f81f2107bfc02a0c841070c4036988817f807bbd1d43a60ca0100edb3507293b4ec10638402614d81) (cond (Nat.blt j 25) 0x10fd9748040329d18148800cb9800402e6108152c56e984a32b041b7c00dc977041eb10b974280771d08641003fc4b049c3f81fe953f066b81fe70a298ba32a041ec1eb107ab41f105bd07d477985b32b0418a007a901f41cee4b37bb493065b14003f04a43f44844ac4903ec3903981d2307f881cf70eb0ed073ec1fe607f803a0037299c1074a003194d4100cb656043ad284032e8dc1070ec1b6b5380669c1a39079ec1fe00689c1d21062ef7290c6414a9329ce810eca75804029cc8c1087320804b4c1e01ef206e901928061d81e41d01c6a0e97328041d81be5ce986c10eba328041ea34fd754a32b041de806f975b31b0529001d484017ab072fb594c824100b532504193a00ba5360400f6073a01fb1982a61b04a070fc984ba63a054bc00f3073941a27079a41faedca743907729c864184ba72a050e9ee662e9d28152a00b982207728c4241982a31b0400bf0ed0ea0eb0e406f070077841a21071072077cc1e3b07406cc41d56d5198032e9581113d41e81ec1f51b41c6406feb297592c1ca7d65b041e223af5b0001b29070b4b363002f82e83983803a002a615c14e8063074dc02a54cc1341f65068076e819fa067f819fc00a54360402950c41068069078c80326080100c9524041dfe06c981a96aa572e8e8173706e0e98528041cc18740d3a41b20070932b6dd281339 0x107b8b257592c10ec4001a11731a217817e17a17d1a61a017f1a8416a403729cc106fa43b6a4a010eda95805d06fdc032a11810ed00c9644041fa100dc865041da007fecf068f00321d101065841da300b6535041ffb301dac07ad13943b01fa600cba6704197b00cb7600468d56eb00c9844041ab106acd1899d55881ee7064b64a90c6811290b46625a507ad81eb495cb64a042f832548201005b05d85dc1daf07c841df1072dc1ca306eac18a306bac19750dc9828043726120107fc03726160106aa80329918100ca64105faa90f2c6c1178075fe9972d2c106af81a2c07ab81d72060e419f262207a9818ee079c16ac1ef200dc6320553718e8174dc63a04d84018c40c107dea9872c2c1063b4ae52b03c827e053a53453c005a458c5aad9508641060fe9f2d968142f004fc59c1f2907cad5a83b7216010edc838043b720a0100dca85072b6e128100cb85204032a148100ca83204032a088108282f079d01ee2067e82b81fed001d7613d13813512f13f13107900cb822054fdbb41f700770720f70f9074b81ff507fcc1d38074d81ff907fdc1a70074a83ec18f2068f928c1eb20fe544801d3c597073b04852dc1ba2071c98074b1407ab0268771d004ec032e9c0106a06b98ba72a041ebb4a30f2dff5ac17ac004c04d84dc182d7b43fe070004b848c4e04d92c54e42d403f65941))))) (cond (Nat.blt j 39) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x107d0640778c283e072069fc1ef90f200ca9440402a508c10a2b02ea4ca01070d1f062066881de40a0f41b90069881dee062a42a81ee4060d5cd818a407fd01c303c2bc3c81c2653b72f38283917d00a9431041af506bdc1f2f07cdc711aa54a10c6815a043c070d90c57a41efc3f300954310401a91bc1b41b61b51be1b80660765bf070c1b127701fbc741dbc0a0dc1ac1a7878197e07bc85ac3d9a9179c1efa07bd81c34c85d64b044811883214820106bd001b5077c46986c46e46b46ec1aef0635bc124641fb9073681db90a0d01a01a7507bbc3a019c1de7062881ebd061f41c290a80eb06ffd4d1cbc1fed541c2d61b065ec196f00edb6504b53b0e98208057883b2a0a0116982a430a054d76dd0c2410069c6ac1daf076b46178177006b46b86c41dea1aa17f07cf06986c83f5207ec9c06c4c1db20a0b41841a6e06007780187b07ad8187607089ca01fe6a65c64b041a335b407b06098d06fd41c2543721086410a1fd0f0480287707b993dc3f8900a9823041ae516a0ac16c5ea076ac19038c1961ca7ed6b07729842410e20ec9858043b2a1601985a61b041ef80cb8518041b401a41a81751a31a017f1a21a11aa497945183cc807ea01889076a02823581db65c1a6407af93bc3d96ac1bfc1ca065a9a895bc1ef4064e81da4074885941e7e06b80f068b04dc3899c1bdd6cc1ee4 (cond (Nat.blt j 28) 0x47f08bc8a48908981e2900d96320403b659414f1067bc1d18d81ca3068841e37063cc1aad078bc03b69941067815d81e2407783b2bf5ac1062f418f900fec960418aa066f003f2e5016b70c87538040321d501068b41bf30c85328047b2616d8ec14aa1754c02221fa1fd1f407e881fa8063a81aa40a284287207ce003b2a5010eca648043b29d2010fe56c076d53b54e01ca1065cc5c81fbd5715a83418b094ba62a041e74075a01a6006eca52e94e8100207bc001e81f31f71fb16607b07fec2957f82d41c6f07c00ca844041e41dfa0a1d42a02a41e28076c01ab606bf01f303c1fa007df01f7a0a39dab2132a0a8106cd403210941c84d62b072134cac10a2fc02a10d41481ec1da10778c1def071dc1c75066ac6dc196f07ecd5841af2be6128100cb9420403b2e40116b854a62b07aff2a28194b873a043ae15201070f8032e10810b1007a079c6e47901f761ec0760a65ef13706c07fb01b41dec0a19c1ec1aa8cad874a0403721dc1078077e01f20531070f81a5b0a2e51d86062cc807bb82e05c418ae0bedc74319071d358ec116c070e03a5d0a016220a2801de3077841f01db5065f4193d6c6a44fc3fa616010f2751701f34782a801bd1e106f5e8070e41901fc1eed52fc84d63b04197a0748801e21b01ba1bb077ec6dc78c6fc7941b57984cc28aa79f0709c1844b818c1fe3 0x4193106bac1a676a60be068a418e1079b41fa71018ba2ed5a75aa53b0bd063e9bc0026823a0a39c1b2407df8193006ba84dc3ae616016626a4062fc8b01a2707e941e6b062e1d32d8e815a42ea5385a7063dc2e9bb40069b5fa598003b2e941008c88fc98c9948ec032a1d415c1e3e6019f85285ac068e01a26066c01e6e0ab06d919b4d735141883b2a12010eca738056b418e9dba7319041ce1066cc1ffd076a5bbc1a67008c08b49808e88e48f88d48dc1e3a4d45240688829d9a41cb6068d01e6a064981ae0542f01b600a2f41e381ab067d16a01f661c1a3e316acf067c10062cc8063c8192e062d018b60638019f26280cb985804ee032550a01073881a64064b83b6e560107e9656ea128177f0638f6e984241008e089c8e88d08bc8c41e3434e4fe067f028598c1cb0068b81e6406ce8f067b96916881e324018ec211062e81cb849ba01923069809064a088002150881067ad2f96ccec92f018e007e842addf00225078c8b313f019f400edc650419f9078e41a2b079841e2f067ad68419ab5a007cb419a307cf41fbb50600c98400613298e81c9e984a04a00fec940402222301ff23222c227229078b05193d819f407963b072a01a26078f018f806ac81e34078a85f47067984068c15f7b3f6a6810638c18ff062c419e36bf28b068dc1bfd30032e98c1077a0c4b51a07801ff22d)) (cond (Nat.blt j 30) 0x1a975439065ee9968106582d94c824173597db65a043d9ae100755ee064d1fc002a56760c97548041c019a1009f0a84a941ee22aa2ac27e068065cc1fac4b70a2e8292906d981fe05f10a58c1e7879712807fc01ea4607dc197206cb01ea606253b1ff5ac10a106aa65f2996816e50fd069a019200f1079c81fe66b3065e953298e810ec95480657298e81285620073ac21b76a0009f41cf0b9ca65a042e5d4e01631071c0027a28999f904065ddd72d928163b00ec75404027e27d063cd59418fbba7d65b04027c26e0a3ec1b3807ec9d3298e812ff0658c1afd5bcda74219059c818eb5b82dd7298e8107394192a72006106a85ff59d3b2ff6ac1009dc28f606ccc196007dec193b0739c1fad064ad8b81a7598ca74a045941e7c069f959018fd067a8027026d26c27526e2740a3d01b314c193e07de41939073941fab5bc0a4b81e632403b68d410f224a07ee81e6e00da632047808dc1cc1d01d403b29d011712892370ecb8580440a0bc1cf9072f47b418e50659c18ee0b975480725f596c1009809a49989c09b89b41e68232064dc1fb40a49c1e3c00da6300403728dc100edc35041ac28ea06c088c17981b2707e856c8307dbc192f072ec193306bb41e67068841e87101db55ac0a50678429818e307ea418bc0638018e8063cc1aad063d8026526a23c0a3a41b2607e816c43b25d201 (cond (Nat.blt j 31) 0x41aed2a506bcc1f27143b21ca010719372550e4100ec95405aedcf8a18f981ae81402ed87cb65a04032e1c011e1ee596810ecb978041ae300be8b9c1f2a06c881f260a190283a073d81e2807ec8a06ad81aec06bf870e873280428bd07ecc32e1d601071c0193932d06b832fb69a816f200bc4b94b8cbd81f3107c881aec0eb07bc07881c602429f30a1802836073c81e240097545041fad066981801ab1643a1d0a0175c963a061f259281078a83b21d60107ffd48d0903fb1d601c7eda6a0400a1e0bb8ba4afcaf0af4b9438c1eea0e407be81ae45e900a9855040298c4c107b986e01c36066a1d32a5508641a95431904193f3432150a010a7c803219501073901fa0c8eda6a04b46787c965a0553258e813fe063ada81c802dfb3f65681fda31090655368ec100ac0b84af0b80abd20b607af42dc1eed06add6f0197d00edc90041c2a14029951415e507542080428c1cb85b307ddb27b69a8100aac28662bc2b72bb07ba1bc42c41eb80b20709b2769968106cf43b69960197da65a041f8021d518107dc13b0029840c1a974219058e821d0820100a8cad0aacabca98ad81c82a41eb00aa0a5b41ea207ab82933065f01a0188197d06dc01b3606906122107fe81fb607fa81a84c84d97ec1a684e80602c1a660a60c974280419670fec85804193485c974a05fb01fef0668c663a 0x106fd02e42e9f981a610a0aae3b65e8100d973406552842c1075ae612842c10eb8408041f6526e066bc021d4d0106cd032e55201b9da65a04193f1b307ab1d76d8e8107384033707e845b8ce8d9cda1043b4428ee0a98c49828ea23900d8632041f6300ed8650428ea07a8938c2a33068bc1f7606d881f3a06407dc84ec1f60232072c01fbe101ffe07589952842c1075320805ee01e7600d8cd901b3906bfc3a1d5201079d019fd0c753280419f900c7654041b2c07206246500c8742055c43fb1d20100cb0cd029a406ccc1af90a17363c19320e85328041b2c85c963a0490ec85480419bc56c067b8007cd41e79125072b47ac032733133832532f0f6a984219044b01f3122307ccc4b41ca10a407d9c1f6306cfc1b2d63230a00edc9704184297d0ed9758042ac1b2f068ac4067c4287f074c41fed07972e85c964a0419291ef06c901b260cb97580418c19b55650679c007cf8215082010e85428042a3900e8754041d2b06bac1fe70040ec975804007ce81b2c07ce01f3c06cb81afa074e9da402fa32632b07ce41b2b144801f2712107cdc1b2162607cec29e6071d438c3b25ce0107507c891067981ec01d50981081fe1074942a320a1c41d41e6100ca0be4c9cbd803b261010ec9658041b2e6b306d06b89d8d8b03a1d4a014b276e9a810678419fc6fd07be019bd063e5952e8ec1))) (cond (Nat.blt j 35) (cond (Nat.blt j 33) 0x10794a433b1fa7bc07ed42a2e3f72995241070c81f6622cda7fd6b047060fdea85cc18611fd2829310a3b44bdfb401b43a63a73a23b03ae07ea0e00ca763041fa922037112575eca4a0403b1d58107347e3351f47b60eca428041fae241b3c00ca74504197e060f86dba4219041a7e76310ae81dee72398cba4a047d47f1f966169d2c10a390037d3791ab3a13a706d478077e41fa1147e0594da4406cdc1b3b07dfdbbdbc81a2e06e8c1eef36a72000df06a8e90de0e98406c47700ca765041f39072d428f92b307dfc7d8d9c032a5d8106cd01f7c0a4902922060d1ab5bbc1de806e81bf4d9c007ee869c292c3a137a37006947417607dec9b41f7d1776dc073ac4fc1a829270a494292307af42a6e060cd3f81a6a7b307ec41fad07606ea41b7d06ddd9f2a6150a410ed85480480c97538043d01c81d6c0620a0d83a01d7a547610a04214c82010b854080616e58e8106d881a01b6a065bc78c1ebc85db63a041cf100d9c1fb137817e37737306046b0610a3f82a731360a3e89a5207dd130a3f01eb44f50a9941a6107ea01b7407db01d81ba007e902a6916d16e183465d2e8ec106d9d6ac196c0eb1e0001faf17c07ec8dd8dc4d94035d8c8107dc403b5d9417119dd0a3eaa5d50a4163c1681691310a3d42a60068f01f7f06da59b829cd3828f707abd3c01fa306dbc1b7b072f403658c01 (cond (Nat.blt j 34) 0x143e0db965804043c0cb965804027253f011b5aa8046c0cba94804046a0ba95480404686a400287e5af00287d67a010e4ebc046400cba9404043c00da87504043200ba76504043300da95604043200ca952040438374010dc5ac043100a975704043000a875704042316b01094029d95c1010c402ea5081008cc032a1141008c4032a1001010a418ba010a019c022d00ca74004006c00da64604022900ca6400400a0e57d400a0e18b400a0dc197500283953100fe402a1cdc10018c036d8d810018403698c4100f9802e58c8100f9002e58c0100f949d803e406ae801f600a54300403ed00a86130403bd00b65150400a5d418200029740ff0029747fb002974007321304007ea001d8808100296e27900a07fecf88f8cee81a61064e429f7071ac187400a9843043f2dd2010fcb808043f2e0a0106eac1a39069cc6c7f6984241da7f65b041a60071ac02e5088143b0033ad7690020a8cc01bf3b13ad3b83b93b43ab0a14ac6585c2b8a070ec300a975305d84bc41a690a0b801bd3ab3af3b03b707ecd722a0eca958041f92a5407db150ab07ec01b2e06da0e102974078f81e2200fcb95041e3716672222a069f818674028b90a4dc02e1510106aa81a2800eace9c6e41faf07b4a64ccf47f120a822616f0c1e39061a064025d50a01389f003b01b73b33a93a53b107ead1141fad224375129 0x6e1f58ec1006e01e36006dc1e37006d81973006d418e7006d325758ec1006cae5758ec1006c01a61006be61758ec1006b418e6006b019b4006ad4d6d9758ec1006a4d981a2c006a2e5358ec1006981a3900696a1358ec10068e61358ec100684dc801a0b74d63b04017e06694017d077fc017c064b8017b954d63b040179063e80335a4db73a0404fdb5d963a0404fb06aa8052a229013e41b6c013e01ae8013dd52e58e81014981e280149661698ec1013f818ac014881beb013f01868014801e32013fe61698ac1013f5ef804fc98a742a0404fa0628404f9062e002fda43b61b0404f607a8804f0975a61b0404f3983a61b0404ec3f4013c2629cc6810139c19b6013981be3013941eba0139a5c6982c10138d1e004e116c0138128004bf427610a0404bd068a404e20619c04b4065a404bf07bf404be07bf804b307c8c04b2feba7690404b0061c404af07c8404b607cb004b507cb404b407cb804b307cbc04b607f9004b507f9c02b907fa002b807fa404b207fa804b106db404ab221012bc1feb011fb2e994641012b2a6150641012a8282a012a29950c6410129c2831012985c004a01f00128c1b2201288cec04a17a8011f02879011c828f4011c428f7011f8292c011e2a5d48241011ec293f011eaa60c4241011aa994c4241011e03f6ea601011d8187f011d5fb804740cba958040)) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x41c81cea3c2c2d001bb806cad3b401d508811640760c6d860b0b4a077942b3700cb754043c419f6002c69077b42bb9077ac1de9320072ecc9c1b7606e842060ac1b6b0768c1cab060a400a0f81d7e07a983ac2ae8002bb57418c28610b1d03d01e42af90acac1cb906e0f54e81c4a41ce910e943b6e1601060077a04d8293cb8da74a041934002c710760aca03c86c44cc283e00ba8520616e5d2811b90acb81ce2002baf5c283b0b1b81cc2b250ef06eb41b204e20ee0abcc7c42c230acd47f819819c2bad1e73a0071901d83b41885b01ca03a712e0c2064c08b592330649c1e7d078842ae11400a4d88c5a5c1ca2001db9b7da65a04196e002bab4c18c1c6e07dfc8c2d3694e8106dd002317fe008c01876008bc18ba008b818e9008b41924008b01969008ac197f008a819aa008a56d41a2f008a17801a33016fc1a6e008981a72008956c41aa9016f01c6e016ec1cb3016bc1ce6016b81ce7016bcea805ae533016e01ce6016b01c37007e81df6007e41df7007e01df8007dc1df9007d93a401f5333007d0d8001f3b87d65b0405792b0016a81e2c007c01e2f007bc1e30007b908401edb85d64b0401ebb75d64b04056fb7d964a04056d06f84056c75b964a04057d078e4057c06fd0057606fc4057a0618401e1078e401e0078e801bf078ec01be065e801bd0668401bcb97d63b0401ba 0x428747ad2220b1d01df07b4079b90a88c01a81cbb0adf0ec8794df02d6f2fc0a188bf42b20070ec1fbe077b1ecc00a9b42a751e11f81b0302bf7077afae7e9ac10b1884079a090ec0075433046d0bb43ae5d601002a690779c1df10a9c43721d60158a075c83b71d6011ae0adb498b1f6d9281c7dba6a041fb30a5fc00ae9828380ade82a680a9b01e2e07980286a0abd93dc1fb285cb64a0401b60b4bccbca1a50075423042d38073a8196e0a9947b02c3b0788cd881e2d0a9a41e610afb41c2e0660f00e60cb952804c982f86a42b76142b6e0c8742804025d0cc1078a03dd3c6172e5281002b7e0a0c02a3c1e7070c81dbc0b4a4ca440e1322db9fa6b042a3f0b0d41dfd33c0789c8bc6882b6108d8c7060f400b49cc9c325cca010be070c8bfc2a3b077a41c353386ee0f20b3f01f7707de41c600ae9c21d48201b93da1b041c63529310a042afe00321d4a0100c87520509c1f731af33c4720ecc7ed94a071fb6928185b942a0650b686c10aafc01a10af98287207406e482a320a8b81dfc077b8c1a2185c42a03b6dd601082c370a6077c42b3b06cf83f4032d0b87428046981a41b3b0ecb758042841b76076a8017d0ad84025d51010f90b18c5c0307707617f073d019fe072f43b81941bf2fb656816e500021d5101071c81cec0accc5f02c2f0f54436dd0a01001bb906cb0217a12f) (cond (Nat.blt j 38) 0x509509c1d6400cba650418e61f10fd10506fd419f3001d2622f56a22e0acac28bf0a3c5ea0371d5201142ab2066881d611ef101db6ba7f65b07ee98424106fc419ef0041419ee5630028ba7a30ac9803ee9941078b41db1065d03729d2010dca648041978067a81d3a53f1e8002ca607a982ba82a80b2d82baa2a90b2e02bee0aef0fd81e6806b942b220a3a028780dc7428051882aa9078a41e257f553b0020b4946984a82bbc008842d7a2380b580af02ab50aab4ab4de81ead07506a811a41842be51f570321d520106e0fb1f32231fc0afb01d0c42013bb2e022c272510737071e02c3533b23e9ac13a107f905c0334183b0abf03a41e260a1c80372558153406b841a7006afc1eb70aa8c02b417600b610304036e8cc1fba320907fb2c4241c8dba6a043981feb060d003b65501076801a6954dca3a0402670b0981c7e060c723ae9a81c8db65a07fae8c64116b002a78132077e81ab200cb654041c68068b81a71061b54da3b041a2cc8edb5a041c77010d0780ea01a6b2230b1b828a4ecbfa6b041df500db961043b725e01071cc1c62077d723b656810f93ab071b50c41fae1210af89ca54c681002baa0b4fccfda0a9e81e720a9c81e6e0f2160143861f2e568136c1e81e1954ba3b042c660095422041fa9077b41ca50aef41c3c0f4128071a01c7b002a6e0a9c81e380a9d81e6a 0x42c37065e82c3d2ef201d7a068e01d354a206cd07101da80a2ac1841c3a158a4590292d06bc81cec4fbfecba69041d7db9d754a042bf106ab02bb507ca5d7800668c6c436e9d201625b9da74a0429280739c032e230241da207684000cba6104580bf859958c19290a8e4cb08b82a3527d00cba76046075fffb2d8641069bee9d4c6411ea1a8079811881aa31400e6066070987a85c990abbc2c2b065b82bed2ec0b3ec2c312fa16207ba4b06ca01a6d14ca08a832d842010853108041d7a0a8bc79ca1a5066ec1d7927643f0689c1a24c9edb7a041a25069fc01e60afa4ba02cf71c1a692f613e074f0994b07b943881881c2216e546101c6b43908836a001eb432900da613051b82ba5069f01e77012b018fe26ffdb61090401e10af90b8c2cf200cb767041a630bc701bfc1683c2ae52f0138068883075c9d6e98e81065bcf0708c00ba2b7075881cfd1662ee136074d0015084c106d8419ff23c0ecb658041ebb23a601bf80a1c47070804a8c4e142f0aee4325d4a01c9da74a07275d52812fe07bb918c1a71079b327b5d2810ade5d0b586c1002c9206fc86d84f852e612e074b08d02bfd26a0b384943a122264063e828f907b9c2b370a7f54cad82c1742b61b0418fec9db74a042bb000b884a81d282302310aeccacc2ce10aed4ad02ce30afe42d320b2c41eb130306bc01e734291b1)))) (cond (Nat.blt j 45) (cond (Nat.blt j 42) (cond (Nat.blt j 40) 0x116d0708c1da06711a9079d81c251f7070881c671b8003bc1e73069f01b675680b1ae616d92c1008a82c2d32c0b4ec2c7133a1a21260a6071982d210a5ec2c3f0b1ac6c81da0066b81e42b2f351e4526930b805f071f6067e4909c101db37af1f30699c1b685fa079fc1db617800ce46841d7f2bd0b4d01f32241cae5f906c941daa12f0718c1b670a5b04fb2ff69e8106e941901cfe0aaec5ac01230a30b0f089c2c2a3290b4e0cdc5fc1d7d0718c6bc1d82b2c291d825d0820126520af05e03142ab7067d42c67066a82c6d0b3f42977065898076bc25f6079ec1db2174001dae1210a10b0e8329d0a011f04732a206d8819f10a4ec2172076c01b20073e9016706af01a6e01706dd81c3d107b41a61741abb0042a007c8418d2f81b60070f1e9c19ef74ba63a047ac1c53a82938076a9b06dd01ab9dbaf65b041a3e0029340a5812ec1e801a61fe0affcbfc2d2d0b084c802d2f0b194cb85d82d7e08293306f003e41e4025d50013b332c174075c86902c3d1fc0b18c1c380b3cc296d2f51c1f250dba638041ca046e95ba63a057a81af647106ce01ee9082a63584d88e80075070d4ca51b11c01f2206bd42cf00a5a97a41c7e171075bc9dc1d7d068ec2e984201074de52e98e810afd1e7ccf01f2c4a106abc1eaa0600aee01840345f8ab05a03c81c81c321f60650abecc985b81d6c274 (cond (Nat.blt j 41) 0x106d075801b695320729c8e4ce07cc1f3a06fa910aad801680e826c0e64bb0630b7b02ca106cfc20aa0669c2ab70aad4ea82ab306ea0be8a808b42cab3e7070d87c985e223806ad8026b1670e72e70b8ed21c9e860b49829a20840c1a6b002dea36433f067a483341f03804b80b1fa165d0a81294b56f829ef0a252f23295b742a0402e20b8d8d0c98328049d05843842c7a2650b1a0d9c2d760bf0ada819c1ba32fb4b40b8ec2db85e80b794bd490098541047a86fc32614a015b900c98520429ad4b212569cca81387b41a2e0a5e323b6de8107422a071e800b2e17a568d4a0c4281277004e42e450a6986066842e33509c88f42c3e33e0b5b02c6033f0b5b82ca436d1b52f10b5a0ae42c7c00985440402150981078b82cb6521078c05ec5e801360b60b1bc8e82c3d33c0b5ac2d02b3f70bc02d370acec89c365d0a010a688025d0881065f15ccf26d234071d02d2f0a6a4bb02d6333232d0a6ec932000cb95204707ab0ec81a261f850369d0a0100a7422048ee569d0a812e21e0277063fc2ca50b2b429770aed42a7b16d22623e67206dc15e07a019f7066cc19ff067e14a9cc68106bd83b694a01066988802c710029b40edc958058802e260b0c4cc42d3f0b0cccc82d610b1dc2ceb2770a5a42bb50a59c1d2306bbdd0e986c106dac1bff107e2571d0a8198c742a042ca60b1f81bfe 0x42c270a7b5cc72c2c106aa0058285e5c1aec3a514698e8c1e2e077a4f8cafc2eaa2aa0b2aceac2db90b2b4eb02dbb0b3c42e2a33e0b6d42baf4cf10356f3752302ad442ce90b49429ed079f4ce01da0570079fc988036e50c10b91e92ec1e7001fdc541aea3402dd51414c2e272a70b2a8ea42db82bc3a200c7545042bab3c1be41a21220b7e58a42ced33a0b6c42a2d6b92ed3363429e907088cd0ba4bc499c8ccbb01b69071c081430ec8538053d569155fb00994cd02ea406385cba4a047842ce2239079d95a4007cdf23b692810b18a90b586c100af60a9842812a70c9820804000ba740043a08f02ae232903236dd2810c00a6b478029b962606ee07f81bb90b2dc1bb7002d6006ed58cc1a2a85cb74a054f02cb5079a4024206adc5c43c41cb10b5b029e63290b6801f746650b5d1aa0af0fc08d8c8c29b80aaf02d3e0e2729001ac8007542704aa05bc3bd2802de62730b1d97d82cba26f154e029fa07df019ae0aaf8207dc8fb82d722340aae8c8400aaf4c8819ad069c97a188111ba62e07cd41f650b00aae42abb3b02b02ad32006dcd7f01aae4bb3f6e6815344e1072d723b69e814f8002def0eb072ac2d660a780ce87d42cae46007988aad39420ad0e30b5b81f3007db81bad0afa81e766260e8001f77073cd8f81b6a0a5f41bac0aa002ded1690e90b288c842d7808cc41f76)) (cond (Nat.blt j 43) 0x53842bf40b5c02ebd0b5c82ee70bbe02dea3f228fe819374c3f6d8e010edb638042d7a23237b1a70d541080436e6160133d0c1a2f3392fd1a70dc9758041f7522e07c8c192f46917246f5e40033ec10b0b5a02eb32e50afb860d87548041aae0b7c41f6f002de2242d680bad4fa8257f3f233023b18d980202d650bac0b882bf307fac2d673353ef0af94293b3ed00db9350419e4076dc1efe0ac90193f07ef800b6fc60b58c2eae2e00afb42bf10b5942eb23ef064b15f11e433632380cba658044f429ee07ec81928002dbd102d610bab0af82be707dbc2d63331079c11fd38b1f6d9681062bc3b71d20107bbc03371b71370b8b81cf7182bec0afa02be44b107f901fac07da81db107be01f62378068a019390b6e82dea07ee01f660abf829340a4c8fa819b687db65a042cbd63d1a054db63a042078bd4c0ce54b002ed75db64a041ba706ea401b21320b8a4ebcad82cb96390ad4e306a063078e81af83b100a7545050061301f7818200237f002e332390b3c8a90fb0ad82d2e2e80b2d0ed02de20b2d8ed42de40b3e81ea60d95428055e01ea700d97540429fa067d47c450cbd0063e06f1f866c002e2f07a895369ce8157406df81be506e801bec07cc570aec4007dc8b882cb03af0b6f82e2d36c0ed9818041b6d06aa0af8ad08c82ceb2e0079fc9e81be852206a941f6d06df01bea (cond (Nat.blt j 44) 0x131254eb4283c3ae2a3361627342b720a6b82e6d065901974c8db53a049cc19b60a0cc2a61c8dba7a04f941a640a6e02caa3e06b000c9836042d250c9320806529d4e81a75b60b045e0ca1d42812700e006bae636d4e8100236b0023b700a0a8d49a01fff6ad0090b7f81fe207ff9ab01eeb267065a001433b400dca63041ff05ec065980182c2b0b0a41ffd07fbc1ee8065940102d320040b48c00c2e680020b9a40742d7a0bb94200bd82c270b08c2bff07ffcc07df41dec08de49b92b8601b0b5e02ee32f50aff8b07df02d7c0bbc4207df891a920bbc0682d770bb88bd02c2507ff42bfd281f7b077a81b6b2ac10d841eb02652bb0b5e4d9c2ee608bb49ac18f3074a01d690190b5d82ee12f30b0901ffc0aff0907de81de906da8aac33604b40b0802d783660b5e82eef0b7d81fbc1e207ef92a86b01d272e24b6063e41fe8c7ed95a0419fd4b60032793bd5c2d740bafcbc42c2207fe82bfa1c1f780779c2dee07dd82bfe07b841c664b116f07f981fae07f901d29064e8ba41fba4a8060a129029fab92da1b042ca90150b5c82ebd2ef0aff02c2007fe02bf8141f76077941fe02b60b5d0d882ee10b5d82eeb33b068dcd84c952f81fb82e92e70edb548041d260b6c41fe307f853e018f4092ec1d6307dec1ea30688400afd82bfa23307dd832d4ca012e00110b5b82eb92eb0aff01ff4 0x107ba655298ac10b7ac006d423073d0286c0b1d0eb82bfe06bac1be067406ba42dea0b6b81eed3a162c00406806b06c42106ca428270b19d0881cf30a1ac2c734722ba07bd0d84cf82ae942406dec1c3b07eb41ab106cc41bad07ecc1fb70087422042bfc06ebc1bab5b81a707acc1b7b0b6b02da00b7a00261514107ba83bd8a419bc37e001801a4194f88dd4add8ed00623ed34ac8606eb41f2b102ae60a1a050768ccac30cba5380429f30ae9c1b7a0ef0ee07cbc006706338facb2b008307684ca42ae4101f2906eacf80ad4dcd8e4efc1b3f13e0a1c03b43b81f2e00189d0663bf2b43726387cd06a901f2c0aab4ef81ced72d0aaa41d74196f0aa42ba50a1bc29f13690738c2a29078e800652a909b882d38302ae20a1901cf10ae9998029f000189b0600612cfa082ad3bd2b2370636741aa213f3f40b2b41f2a0aaac2f3a0aaf5ca8032e61c10b7d82862073bc1fae2a70b2f82ba40a7b9d2e94e8107b9d8f41d6a078d43b2e12010bc842d7c07afc2db8377073c42cf8751a60b069d7586c1b75d61b049d81bb701a10f84df8da42e9d4e0184a753a04de01bae01661a5d044eccaa0d998b12069e04d4fa82ca30d87538042a7e3b12780a18019bb0b9c428380a9982b760a6c81968069ec1a7c065e07142ab206e8a532d4e810bbe02daf073a099e9d6d86c13700da7538040))) (cond (Nat.blt j 48) (cond (Nat.blt j 46) 0x41b2a06136e07798cbcd8c3b695201461074c828aa0b2c81bb284a732a041beb5663b696810ac881ef217006c96572e92810b6ec00a77c28c1f81f50f41d2e0a2982cae4ad2f507cbdc2be369077850f01b640a1890c42ea842b98dba5a042abf0b0ac2be30b99429ab0b7cc1b2d302aff06fbc20b88c2dfd0bd981b3206cccca029fd06eb400a107b07c0a50a207a43a4292c2afe16c43b074b028a406d8828600af881ab642f0ba982abe0b9902cfc68d9c1dbf0b2802cac0bbed1e83b7192010b1ecdd90c8ebc1efe2b307bb40261098195ca83a06572dce810b7a030b6d00255090106bf41afc0b7bc1af506bf81d6706cec1b2406ce41ea106c88007407c07595ca84a0655318ec106bb4ce210e986c106bc0bf81af206cd41b36001ed343107488287a06ce028360aee01aac0b3c90942e7c0aad02ca236d42142919be0706dc42d6e0708a50e986c1082df7636075901ef407d8c1ab406bb8906ccc007942f07480287806cd828340aff81aab0aed908c2e7a0aac82ca036b3ff31521cca812829ef2000750773c1b340a0c82c720aba90b41cfe0a1d82c7e47d2e507bfcdb0da50842e783fd4250b8f82e3c66a067a5ef01c380c98428059a92982d6906ff59acf9c326152010c872080529883f80aab42ceb0aec698ad82c106a9029ea94db73a06576dce810fd9428043b655201 (cond (Nat.blt j 47) 0x1003801e02d82d42f51d81d670a2fc2ce74e632e07da0ec91a82ee146e47506df4287b0b2ec1d4f37410dac7464009854704ec82af80b4d82bfc0b7c80214c901071d861c2e2f073b81b731ed06dc41b753b906ddcd802e350b8941da806de01ebf06cd0de400b90bd311e41c8dfc1df700dba52041d253fd37333f3a0070bc2df10b7bd500dc952042b3406606f4800b60720b10af0ba0b0073d51c01d610a2e42ce14e032807d881bcdb8937c077d11bc1b770a1d42cb54640baed1a0d950f82af30b4c42c3f0afdc182976dce810a6f81aeaa53b61b042b310a8bc2e25070841b3f181e3507c86a16d8ec10689836ea0a010cf841f3007cd81b69501d713380b7f5094c428106dbc1b6e002a82e2d0b8acb06d80cd800b30b2469074e828b20b2e8e941d2070f0b8c000ae0b206737446706dbc286d0b2b48081cfa06ea81cb20be902de70b8bc1a4e002b41a42c47066373077ad19c1d380a2c02cb80acb02b2e2cfb4614194306fd1fe818213a4071b4fada941bf507dcf23ae968113607ddc00af0670ab0a6465074d828ae0b2d92d4bf41f370642e60c52440636703ba0b898283c1c2615020168ef82aa50ac9c2d6506fdc1bb706ed800650a90ad0a40c73ee06cacd9118c1d340a2b02cb44b32fb07cd4188b902e2606fb983b8142b2607bd85d01b29182de0002a02b028cfb41bff 0x100a0b92c71210f8142c6246b36f07ea41caa0aaa93942d283f60b2d0fe42b2e0b9f82e78728070c59b8186b6a90ad901da80adf81dad94b732a04e841c793b3078a0283f23017c061a4cccfe42e710020f53a90020b62401cd84018dec0151800110c800d0d80082ea9003dc3b82bd2b51f41d7e0a3d82cfe4fd36507dfc61d3f82e94ca010da532804029d4cc1060a00369d50142c323324003c82ced0b3ac28ad23f06ebccd000f10ed0e80e7490a8f76437b4a7075e028f00b3e0f8cd075941cb40cba758040329d40106ed01d6100dba7304a9c6bd1c880bacc2b670a39403721c410e5070d86d02c7a0acc82c2a06cf4f942e200b8e81b7406de65729ca810b98c2e3b3f716707cd6176dd2810ed85280403b61501076c01cafa73b61b044c400e746b47d075b828e60b3b8ee42b6407207306d3294270b1d836ea1601070e5bb41b620b98c2e2707d985ac8c01a383fa001f43943901d2047b075b028e40b3b13acccc1f6d3b70ad892a41b6b3c2830070e01c01c45e41ec1b610087522042fb60b8942e6107d905a41a3606e3f832622e002e41ec38c2e9cd87b51e41d6a0a3882cea4e933107dacee053b60b7d9addad82ec2cbe0c1c2707e941a22c8da75a041b6807ca82c18bc1c3b0abbc7c8dd400790e1477075a028e00b3a139ccbced1ad5ad02e42cbc07da4282c072fc1b67)) (cond (Nat.blt j 50) (cond (Nat.blt j 49) 0x41cf80adc01e710b2911942dbe00cb84604488032e15810b8a81fbf074d81ceb0ba882e7406ed51d656e9d2810084313042df66fc46426d0f586c10aeec32e60e0107cc41ebe0ae80ca1c428142b971a051a0006313a0640610ad9c1efa079a02c7b4615630b5850b02db55350ab8c1e200ab8500b97328042ba00adf01f2d0f9077801fb70aed9bd9bdc1bb606eed0a184281b83d61b042dee00181f13212b13379b13607eb11842b6300ba75204ca0fd42c760b6c01f360b98428041fb70b90bbfc1f7e0b9ec2b7b07df41f273ee076dc1e2233882b741a0616e9d28107de5d06982c1071a41ba5076a41e61077dc1db53b2019683a1213012d12c47a37e07ee02d374220acf42c710b6ad3c93d01cb90aae460addd0101f7c074b41f7817200a95470402a151c11f6071981fa807eb81ba20ac071bc1f21077d02e750a1b4fa0fb81dfc078f81df93af016417503944a44b4d0b1b93c402a14dc10aacc2d333fe47637a07ed01cb50aad42e1cca010adc81eff07ec8efd3b50814d02b380a3a02da60b2f82f950a186c10054215041c392630bb075ddac41da3852a61b042b6b076bc2ba50edb928041db34f007e8429460a19828683ba07280d84ea03a0015040c1075f846fb00b853104ed41d3f3ae078ccd8212dd4a81070076fc0075f88c81ef6077a41da7004881c63061ac1d7d3f5 0x1061c46d4df41eb8b8d975a05647c0b98548046202bed00db87106d761ce81b4d873a046b81f2654b872a05b0bc8400ad0b39159c28c02a151410a08800ab0b6a11cc2ce24c2efe284a82b2a002a42a86802a02945dc2d334780bbb42da74720aeb4293d0b3841c3d0bd842be507106c373482efd0bbe42ef70e18090aca418780761290af9c1dee1d2e5db81daeb8da75a044ac1ead0afe212dcca8184ba32a041ce63fe94cb72a041ca1b72d61b042e320028c2905e82881ff00b4b51c82ee70ae9c1d69081e210afdc1fe40789818e30ed071f029274aa071f82e31005e42bf83bc061804e400a10a21750a01781300e1a82d2b4700bb942ba50b5fc1dfb0748a52e9ce811a00788c2f2a0afd02bf0077f81cbb1d2c0ee828221373b700fec9504ef12d3f69c86410af982e14ca010eda858061529cac1062ed19401290a6dad769ce8117b001e05b81d85901e41dc5bc1fe50b5d91842b7c0b2c02dea47a684941fef078e5cc01ca753c07cbe172a12815440aed44b8e301fec0758d68801cc40c10b8901cf747a842d61b042e7f35ca42be9077cc2baf1d207bb4007407512316916b0b5c92d4ee41ff34600b2b11b42b780bce10ae1c6810db9758041e7b07ba82efc0af881cad0ceb044ad00da84004007fc819bd3a70a7a129403a9cbed84a051f82e2eb4da73a04006c06d06b160) (cond (Nat.blt j 51) 0x14c1dc257f72807242d0729c2ded0b0c4287547247b42a0e00635280b5cc1c2f07807199fc42f2b0bd9d3f8286a624007a468429e8481d81b6b4285220a8b8c0d5076f87c9100cb5440556924bb0610079879c78c79519c2c2e4fe5200a7981b69426062b81ef50be802d05f438b90bca02f640074213054dc80b49429b30a6bc29a70728c2a690b0942eaf18021cc80106cdc3660ca015324b60074313042de2070dcf955841f6442b831a0405384f5b4d973a054f41f6107c8001bf0a6f81b613fe0ac5ec0a0fc54b10a9801f600b50baa01f02b68006f86f53dc2a230a6f4706d802f710b0dc28a03fd062941eec0ab07ba01f41e2c0a6a51902ea70b7842cfd0b8dc2d6943ba61a04454ba62a041da30bce41c3007a990ae9868107a841f3c078006e81b3c3f9076bc78c32d506010c01b806ce8fdc187f07b981e3f3fe681813c401b7252a41b390bda82c30073ec1e3e854a61b044fc2b3f0664ef3f90640a1853d0fd801b50a6d01e3c075f12942db80a5d001b40bc16c0a0a95ec1b363f31bd1830a7f6d7698e811be006c81b340bd942c2b073d81e390b3c4ef0fd53883b2d020100b54020401671af0b6c86e4297c071b000b80b71ae1660b6d53e02d610b3bc2bbb4a03fc4a64b00a0d928cf0b08c2bed00edb94041dbc0a8c036610a01b9d975a0428ee0a7c82e7c0b9d002e5d401 0x10030819400848001f00f31ef1a80a7bc1b72079dc18b70bd42f0b0cc1efe1c029d4dc1081ef90770a6e91d50e82df20b4b82d7a0a1dc2b784e40b77774f6073fc1eb90bdb001ee1a6156c829ed06dc10b50d01ec20e381a1f70604e1071a819c01ed1ec0ef1029ec0ba1a306dbd0b02f6a077a8fb0029d51c10749020a0d18787d401eb0b0c829ea06db42f7e0b1901d2f079c82f2c156801ca80a6e11ccfd43853fc01a21ea0a7a41b6c0bdf42c63074b82dc1e715b1))))))

theorem ok : empty (outer blk 52 700 53 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 52 700 53 CC8.ok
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_case2Proof
