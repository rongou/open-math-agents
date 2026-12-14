import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1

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
  h 11 12 13 = true →
  h 0 1 2 = true ∧ h 2 3 4 = true →
  h 1 3 6 = true →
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
  h 11 12 13 = true →
  h 0 1 2 = true ∧ h 2 3 4 = true →
  ¬ (h 1 3 6 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro p1 p2 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4
  by_cases c0 : g 1 3 6 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 c0
  exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 c0

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1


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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,true)],[(18,true)],[(564,true)],[(310,true)]]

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
  (cond (Nat.blt j 26) (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1004ec21484201004e41d484201004dc19484201004d42d084201004cc29084201004c425084201004bc21084201004b41d084201004ac19084201004a4150842010020fc004983fc10c8420100700fedc504012500fdcb404012300fdcb204012112000edcb40400fe00edba50400fc00edba30400fb00dcba60400f900dcba40400f700dcba20400f400edb970400f200edb950400f000edb930400ef00dcb960400ed00dcb940400eb00dcb920400e800edb870400e600edb850400e500dcb860400e300dcb840400e100dcb760400bf00dcb7404007800c987304007600b987304007400b987104007200a987504007000a98730400b300dcb660405402a6194101300a98630404402a6184101100a976104006700d876304006500b876504006300b876304006100b87610407c02a1d8c101d00a87610406d80098765040656009876304007900dcb56040480261d5c1010009875504044021d954100f0087653040280261d1c1008009874504024021d91410070087643040000001f040261cd4100000003c100876330405c02d0c90101500a43240404c01d0c90101100543240403c0150c88100d00543200402001d8c4010060065313040100190c4c100000033c1006321504000000bf04010c8081006006210004010014840810000002bc10042102040000009f04000023c1 (cond (Nat.blt j 2) 0x49e0372ea201009d8372e6201009d03f72de01009c8372e9e01009c0372e5e01009b8372e1e01009b03f72da01009a8372e9a01009a0372e1a0100998372dda01009903f72d60100988372e960100980372e5601008f8372e1601008f0372dd601008e83f72d201008e0372e9201008d8372e5201008d0372e1201008c8372dd201008c0372d9201008b8372dce01008b0372e0a01008a8372dca01008a0372d8a0100898372d0a01003ec3698ca01003e43618ca01007d836d0ca01007d02a50ca01007c82e10ca01007c035d0ca01007b82dd0ca01007b029d0ca01007a821d0ca01007a02d90ca01007982990ca01007902190ca01007881d90ca01007802150ca01006f81d50ca01006f01950ca0100790372dc601006d436d8c601006cc3698c601006c42e98c601006bc2e58c601006b42a58c601006ac3618c601006a43218c6010069c2e18c601006942a18c6010068c35d8c6010068431d8c601005fc2dd8c601005f429d8c601001fc1d8c8201005f0190c8201005e8150c8201005d4298c4201005cc218c4201005c41d8c4201005e436484201005dc2e484201005d42a484201005cc36084201005c42a084201005bc26084201005b435c84201005ac2dc84201005a429c842010059c21c8420100594298842010058c1d884201005842d484201004fc29484201004f425484201 0x40330a98643904036836598764390402a8edc54390403a5edb543904033f98754390403a1edba92904033e33ba98762904037dedb9529040337a9875290403383359876529040333a9874290403343319876429040274fedc919040371fedb91904036fedba91904032c329a98761904036bedb95190403283259876519040268edca319040266edc9319040363edb9319040262edc531904033fedb53190402f998753190402f7987431904023aedc9219040337edb9219040236edc62190402b8a9862190402f02ed9876219040230edc52190402e998752190402e798742190402ae9864219040220fec32190401fefea32190401fcfca32190401fadca32190401f8fe932190401f6ed932190401f4fc932190401f2ec932190401f0dc932190401eecb932190401ec2af98732190401eafe532190401e8fc532190401e6ec532190401e4dc532190401e2cb532190401e0f9532190401bee9532190401bcc9532190401ba98532190401e0fedc9090402bdfedb9090402bbedba9090401bafedc5090402b7edb950904027427198765090401b4edc530904026d987530904026e26b98762090401aeedca1090401acedc91090402a9edb91090401a8edc5109040261987510904022898641090401a2edc31090402a00fdcba804027e0fdcb9804027c0dcba9804027a0fdcb88040)) (cond (Nat.blt j 4) 0x1011e32ea1da41011d91cfb661da41011d11c7b261da41011c91bf7261da41011c11b76e61da41011b91af2e61da41011b11a7ea61da41011a919faa61da41011a11976a61da410119918f2a61da4101191186ea61da410128ffb6e564101287b6ea5641011fffb6d9641011f7b6e99641011efb6e5964100debb7219641011dfb6e1964100ff32e5d964100feaea5d9641010c3b61d9641010bbb21d9641010b3ae1d9641010ab2e1d9641010a2ea1d96410109908fe61d964101091087a61d964101088fff661d964101080ff7261d964100ff8feee61d9641010f7b6ea524100cf3b729924100fe0fd7e61d924100fd8fcfa61d924100fd0fc7261d924100fc8fbea61d9241010c7b6e55241010bfb6e1524100fa6a61d524100ec2a619524100fa0f9661d952410109ffb6e4e4101097b6ea4e410108ffb6d8e4100c8bb7298e4100fffb6e98e4100ff7b6e58e4100bf3b7218e4100ee3b61d8e4100edb2e1d8e4100ed2ea1d8e4100ec8ebfe61d8e4100ec0eb7a61d8e4100eb8eaf261d8e4100eb0ea6a61d8e4100bb3fb714e4100fa7fb6d4e4100ba3b7254e4100f97b6e54e4100b93b7214e4100f87b6e14e4100deea61d4e4100df0de661d94e4100af3b7290e4100ee7b6e90e4100ae3b7250e4100ed7b6e50e4100ad3b7210e4100db6a61d0e4100ac3b7190e4100eb7b6d90e41 (cond (Nat.blt j 5) 0x1016a661e8cac10138e6298ca81013865e98ca81012fe1e98ca81012f65698ca81012ee1698ca81012e65298ca81012de1298ca81012d5d298ca81016ca6290ca81015d61d658ac1015d95ce1da54ac1015c61d254ac1014e219254ac1015c15b61da50ac1015b95ae1da4cac1015a61d24cac1014c21924cac1015961e590a810158e1e550a81011f55861e58ca81011ee1658ca81011e61258ca81011ddd258ca81014e61e54ca81014e9da150a81011c5d218ca81014d9da14ca81015b14d1da10ca81011ad51d8ca81011aa8cb0c6c10158e0ad8c68101585cad8c681011920caa46c1011894caa46c101180ca994681014e66298c681014de4a98c681014d60a98c681014cdca98c681014c50a98c681013de1ca546c1012fa18a546c1013d93ce1da4c6c1013c61ca4c6c1012e218a4c6c1014953b61e58c6810148dca58c681014854a58c6810139e1e54c681013f5ca18c681013ed4a18c681013e50a18c68101389da14c681013d551d8c681013cd49d8c681013c509d8c681013bd5098c6c1012d61ca542c1012d92ce1da442c1011ea192442c1011e218a442c1012b61e54c281012ae1e544281013add2484281013a592084281012f5098c42810139ffb6ea64100f9bb729da410138fb6e9da41011a0f8bb725da41011992ffb6e5da41011f12f7b6e1da41011ebb2a1da41 0x101c876dfa9ac101a9b25fa9ac101af361fa9ac101aeb21fa9ac101ae1ad661f71ac101be2a372da8101bda9f72da8101bd1aca1f72da8101ac21f729a8101aba1f6e9a8101ab21f725a8101aaa1f6e5a81019c2e5f29ac101a9ae1f29ac101a91a8661f29ac101a899fe61ee9ac101a821eea5a81019f99ee61e9dac101af7b6ff16c101aefb6fe56c101ae76e7b16c101adf6e3b16c101ad76dfb16c101acf6e7ad6c1016cb72ba56c101abf6eba56c1016bb723a56c101aaf6e3a56c1016ab71fa56c101a9f6dfa56c101a976dba56c10198a1dba56c10168b73ae1681018fa1db716c1018f21db6d6c1018ea1db656c1019eae772d681019e29b72d681019d9db72d681018ca1db256c1018b661ee96c1018ba1dae96c1018b21dae56c10189e61ed96c1018a21daa56c10189a1daa16c10188661e996c1018897fe1da616c1019876dba52c1018ff6d7a52c1018f76fa19281017de61e992c1017e17d61da552c1014e3717b0ec1018d76dba8ec1014d3723a4ec1018c76e3a4ec1018bf6d7a4ec1018b76db94ec1017aa1db70ec1017a21db14ec10179a1dae4ec1017921dad4ec1016fe61e98ec10169a61a98ec1016f96ee1da60ec1016f16e61da54ec1016de1d254ec1015fa19254ec1016d96ce1da50ec1013b61ed8ca81013ae16d8ca81013a612d8ca81016ae61e98ac1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x1491062300329d84100cb761059883f71da010fdca68047c02b03514a110b653280516c19800676ed5b216222d31d4a810c75428042ea152016b198542190403a10626e81003b254c1da8e95b04628f0a301f37e0a46e5773eda8659042ea192010ba862804edd5b475f51e73f94fba76c95b06ddb256c1242dd90a0107c648532a05db2a16815405f559af15bd0c46869db252c16345e8009543507a550c6410fdca7807a54c824100b654404190c4201072b6ca85a05c318a14c68123a66c0189c2e9d8a010ba7648043f69da011b0438174da7e95b040369d54167e4e6eda543907a55086412320ba542807b6a14e4100ba8540405266a10fdba48043f6e9a010fdba78043f6ea601000006f04f8ccfc4f72e9d96410fdc988057d469c684f9cedee9b252c112aba6c95b056b43f721e0100a6534042994c6013f05f8985310907a54c4241bac764a05db214e810e801dcfb6ff2ac101dc7b6ff26c1019c3b73ea6c101db7b6fea6c101daf6ebb26c101da76ebaa6c101d9f6fb2a6810199bb73e62c101d8fb6fe62c10198b72ba62c101cff6eba62c101cf76fb2628101cef6fb29e8101ce76fb21e8101cdf6faa1e8101bc663729e8101bbe636e9e8101bc21ff69a8101cbf6ebb1ac101ad365fb1ac101bab61fb1ac1018ab727a9ac101c9f6e7a9ac10189b723a9ac101c8f6e3a9ac1 (cond (Nat.blt j 8) 0x10fc4fd0f2b7c542a044b5cd9ca14c68101bb9299cb64c92b043f6d92013032a19201b7c864a0402a19541a86e95b061aa54e814d6d44763426531a055b848c2dd082013af0002dd088141d214ca814b201aa5127b2e956b41cf42dd90201060ced32a0a813a7b4ca83a07b6a08641325648320a06d320ca8123b56f17a94c82415a8c8da53a076bfa568101585ccc1fc2bedb6a16814a6852a91b06d3214a81019ec2a8192df2a1a81864a93b0403a25e65ea5f062073f7ad4764303b86b86780fea928052dca46117b2402e1d4810b875280418da0fdb75804d80bb04f9bf1cd002d50901b5ca64a05c6ed7190a81b8fdc6a052b0042d7d9cc02f62706e0b9c972a0400ba00fdc9404fd45c4a14bc4ebd0d47002c5cdcdf96f1789cc403b72441061000007f0400000fc13ff3ab3a900da981059983f72a60100fda940403f6a1017fe4a30fd9818043f6616012e742b1650fdb87805d94b7f10754318042150c6016fe3fc985a64b043ee1d6010fd875807b6990e41b8fda6a0449c2e190a01ea64219040434a98543904500b8754042e1d52010b8541804bf006f376c000005f06a5950e413e762f0065437040194c8c14391b30b7532807a9950e41b7c965a043b000706f657b5a90753b73737a47a247b4373eb3af1b13a95f71ab6bb62f0b500ba876050f03f6a1e014e546f442e9d4a01 0x57f09d0594372a1e0110062c5be3743f07be02a1b256c10a853a003bddaea1681a85c92b041c5ce6a1b24ac113d194d85803fb2de010c03b2e941003ca8e95b058d04f8e8837b416900584bfcafdcb406321a10085320042ea0ca01eca831904772907642080402190c41428310a07b2a10e410ba84280405652b513c138002f0187b5747b45e006072856a2aa2662680b75428041b849992dd4a817be01fa1f99a9d9c59b403fb2d8143a0feb98805fd10c42c90d42d1a6432469c032a60414a20b601ef8014c84c17ac7aa7a256c007532406d7260a810b25245644f62f877e7384e21fcb5ca62a0428bfa9886410a31e001242d13c66766d145983f7206015803260481082b493791f74bd002ac9d10f0066300cba81044ddef59a19c1a89eddfdcff87182a8e0a9061ad3f94e92d90e9189191d909c9c996882ea1ca010ba87480530c3f6dda011a1418569003e81cd3c1e013a41f4edc1dc00ba85380448c326d00a8755042881d1398ed007fe0ba875804280183d4f45f00e60003f7290112b7b163663c6646767ab06d07e000004f041f0183e5354f146946353f52d4a942d77516d0a47372650ca87280432a1d2014355730fea87804032a1c8113010a00ea855043fa94e010f733f0bd01b898d18f14c93f89b9de9ad83c03d03da152a4ec1b6c854a053887e0037215410ee)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x1dbfecaa047c84e93b043d47b7dc84a05ed001e6565064e88276ffa628113f0ff0e00f212f26df69528125ec42c03fb29e011e9a74c93b047e42e9d0a0163067a061e0062b061ac4f579c19340710720731818771e830dac03faa54100fec9504b0f80b9304a372bfa6c130372a1a01017886d0be81b18a992e14a811f10db7648043fe9dba56c1265dbfea7a07faa14e4101cd0186c1bd66e50d8150a4c6c1ec93109041a2a1724ec1a85e93b041c88f8b9036dd0a01b7ca54a0401f30648889c6b8b8cc8dc96e1b256c17be061d6ea3a56c10b40b8064915ad59deac3ad8857dc18371295b36b50631b325d73f7a579d2e14a81061803dc5b500f76428044addb72568176fe95a046b42001a42e94ca012fb6fd0602e506c060f4194876ba84a04189dae15281842a91b0550aa46c1543a91b04ae8fa8b060808628431a040060d818402a14dc15e9060a43ec1b5695ddc01d909010d76428041b81bed9324ec17fab84c93b05cdd0aca76db85a0436e0ca010db842806e1724ec1428531a0610a442c1531a90b05ab019ee0f246c100aa82e14ca01853a91b04194c4201831a90b07fa4c424162b831a04bf80060949fc18f8063d80194c8410065425044c83ec3e818bc07000b7653045b96f0a99be8f89da802950d4174ba53a05dae95281063b1cf5fe592e94e816f80db642806db294e81 0x13764019ad7b00ad3720db86480436e18a0150da83e438840ded836dd8a013928d2c40066a4da8ea9eb02a4186613d161066b57c018340ec0af01a8c8f41f03ac05f22785ee060c85c818fb0a813b604fcab08ccab9aa019215d90a6061b0fe81d12b9cc056a226a07b23907c2e02bc683fc03fb29410f312d36551db294e810dc76480405b67f60a2061a0fd89d018fd4da90aa8aa04dc18f70a413b517b97a8182e16e541c19063d48c08899e818ba1ac692a83a9be81a9bd003a50d417ad69fdc2ea1ce016fe52a063908d5b999a018203b000db760043fb5da011cae036dcca0107bb7ca53a06dd324ec133b7f30e9d7ea84a06a1324ec10018ed07a26a12d284c418bc6be065078060f8fb018f3259e8a809f979178018241642c198f063ac8987e19c018b01a241280381bc0181ba9c89e9117ee5a4312200372a5412a7337129b7ca84a05fc1d3294e81a74e93b04371d0a01dcfea7a0400710639818373e5263063b0032ea4c167227827612507212900ba874056ed6ddfec4ec2e150a0171be3aa3e56c100feba5043fadda0100953230418bd1f81ea662062885d036e14a014710b16e145aec02e151017bea84e93b043a8196813e1fc62f060cd4ca442c1062a9ab131f33640dca53805700dca8604032a14410bc1bb23e56c1fec9109049e610b246c17adfb21281003fb21e01) (cond (Nat.blt j 12) 0x1087531805ac018f2064817c819e700edca5055f42e5d4a013c3e1d4a010087524065d6992c1975a43b04e90192e2736bc3661b8dcfea9a07fa990e413740db752806dd7292c1061a802e5c881525972a31b046064790f05b0063d06295a8c18f3065d96ec90dc9528054a99c0eb1fe87064c95c158a54a8c6c10d8752807728c424137fb96ca3b0510b96428040065a41961065bd6d0372606015236693a57f30dc98280662990a81633061ecba403f728c1fca643904372616016b80d86428049819d418bb063956d56dc03b725c1985a32b0616590a8100a321507728c8241ed9643907b2590e4100dc96604db6e3725a810dc6428043b61d6012320db875804dbdfe616d90a81b64ca3b0763b2da81d8fcb6a07b2fea6c1cbfea9a0763fb1a81fea310907193a8ec1009a07063fc19300bd37d064d8ab41b1dc5af589d6066f188c5c0ef49bce8418677bf2221a70bccb8e95b04b444c0e4c4a02fc032a15410eb123a54c93b0729508641fec9319052b13d018e20018f9064a82dc19300669019a2061edf849a9efd8e419bc67d3ed1f51796fb060d47d05a8186127353f06676b6b76212bb40687b2550e413a024032e14c137954df43f6e1a0154a0db7608042bf6ebfa6c14ac4724a652a11ca3e55086410fd5438c4a018270e607406f06e070d7ec84a04016239cacdbcebc02e1d581 0x50bc187d4290b9742804a0660a20a900975410419b3008752606e57292c10ea5efec952190419a42e50732ae0a10db9528065d7292c162e3fe0dc9728044c42c16ee16e592816ec0019ee6332c18fd4028419f01211282b62b75a36e9425061cdcf4b981a382ee6bb4a306487e9950e412ee2f20dc965804f8c03b25941ec9fa6b042abb1950e4107a53acb9ea6b0436e1ca010fecb8806e1f196c10019e40679819b16ab6a74a52ad23137f37d2ac069b018f90fe73b0c2cffa550e4113c13d1f4011e432a152011bd2f5061d87c2df2a16810019bf06785cc029d90a012fc178065cc72a72a6069a1bed9cc7f0029d94c10f76b263637800ba872058e46e01869582ad92a54e8100e953505bb4bdc59018612b2134271fe9531904bd06896806900066c97c5ca401d908810c974280419e25f10679003b728c1066d41bd7e17e8ad419ff6e26221e9006542304cfd037b2990e4164e90e9855ae4130639821d50a01068d8accab61ee596810ed060fae325968101bf8a9ce981a17f1c806dc1a7e5fa065b8196c758642a0430730722a33e1061ac02e614810730686fa06b7a2067d41d01c01d41ec1dc1e406fb2a43a36fd1b4069ececcea43fb6160100d985204036e148106406f0670700019ec0ba642805199a8818ae974a63b0405f423d280065f819b05bf2a466b062cca981a6c671)))) (cond (Nat.blt j 19) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x15e106e12700ca643041a2c068811e8fdbfb190e416697af0fed988050e8365d4a01975ba4b04185ca590681635a64c31b0765bb0ec12c0068e1ac9cb819767b61207e2007642005dcc19e3007632005ae0361cca010d87428043c449cce01994e94898f803298d410b00f906cd819ff0feca9804fd019436e616010650fc00ca313054fec31090763ae5a8100db96407aff2a681230d8feb6a06d93b0ec10036ff0659de9c3c4cc1aad346d46164037299010ef0fb0fa3d90103366fd06594ce1aa516ab062d41aa07b57234eb067d41969cba65390729950e4133533946b46943d069062e43fb262011c3902e594a010db96580659328ec1652a31b04f8bfb28c641010f9bd0193c77c0e673a066a81a71cb9643904ffd5f436e5ca01066f03b61ca010b45f5d8eca6a07b28c42410b8001a216ee064d9dd8bfd9e80372a50167b062959dc1a703260e066b00eca940403b6a5010b80bc0b9cba643904be41c50e8037299810dca658050aae3729a810629438c26ed064ccc84c9545565c38180b157165a6dc01b98192e76e0b872c065c8197c66c66e0ad0e32f400d87540438d7e50c41af2066ec18bb0d85108042e038e6168c6c1eca32090438838c39039439839c3a03a4063f067f019fa5c192906406b91c0ad12d0b21342e22e32fa7275af98a431a0402a615410656f36f1737 (cond (Nat.blt j 15) 0x1a74c62b0407f46e25a6067b9cf0196606cadb8001d509c1169700150840107a98a742a06629d4a810098524072d908641cba743904ecd29c036e9d01067c059818b2dd50e410600727b5edfcb7a05d76d92810ed752804072f064e5e8419e90b8579067841835069bf2e9886415e4069a8ee72e99524156d241afe6f972b0630dca94804372a4a014f17e306be97bd7ad7944c59b59c41a7d069c41a3f068d43729ca016b46b26b066e00d98240448c25d08201392d3719082416e9a75c64b04eec03b0777066fcec81b7806bd9c94192f6f106de9c8db4eb7bd0fd07b12e0ff6819354e70ae705941a6b068e5aac021d48810ba852805206e11b95ea51e4ee199dd5298ec10604cdfea17192c1001a347b86a406bc5c80192a6ec772066e861c50d98528052ad1c5fd72e9d4e41ba5c64b0491c07b46a0068c01aed6fc06499ba036ea0a0182a541a041ae912868de019b6cba543906636e96810dba528043b660a0100a75220767b29e81ca754390406f2063f1d9019ac1c19224b407b13206898032e98c106b89aec372a0a01634feca63907b2e98e410fecb980403770e40620e66ea0dca95805cf419a57a306ae9b85f4030e495a642a044a83e01a30119c1ac03d406bf73b0668c1b3e6e9063cde8419f16e75109d28c36e606010db982804036e6081481981e44984b436590a01 0x10875208051b44cd5b15b8019480c1ca6520904e1200c1b2a760546c1d6e992814331e7069c53fc38c006cec186c06af018ba06bd01be61298ac1849752a05ad819346e62fb698824197da65a053883f81cc3fb65e010f3529241c007ac4ec4d5c03e83a419be0f9061981ab6062d01aee06e8d0e47d261698ac16af2002150841a96542905af4498361d5201cb96219047914f54fc192b6bd00ca623052e83d81ac39c3b148a13658a8106801e91390b5680f26a81ec066d8288183e069f01b7b06df41b20008542406a59086414220db964807299086411bd00ca865054d75fb29a81064887bc0361d481edfca8a043fb5d601001af877a4ba0e707806db5df019a67687ee068d8183406a9018a206af109c032e994106f06e1245bb00a6320057901a2c06c0608002e98cc100ba63507f2e98e413b2e8c4241301ae006af81aba1bc0e276c15aa01af06fe0bf85a742a0418539c36e9d6010ed9858045d531744ed556140772065f0187806ac8021d50810d98548053f138018e0a75c62b06e9718ac100a75420436e95201001b3c76b065d5cdc36ea16010dba84804fd1eec1a233f606ef05c9d9d29c2d0186f06aa418216ef852a31b04684d1626f206af81abc84a752a066128cac10690db9848052dc36e9d20173a00d9842043b661201edfcb9a043fb612014bad8eca7a07fb188641)) (cond (Nat.blt j 17) 0x1642a31b0418a917a0dc9648046d03721d6012685b97b506dddcc49a9d6e5928187b964a051d09f55d76ffb22811ee00182b068d44ed7b41a3b5e71b6792d849c1c818e306ccc193106dac182306fe81c2006b9d2ddb563181ac2064d48981b75106a06bc01b80a10d8541805eb4006e903728ca01b9dca6a041af0652c46c4029950c106b87b2950e41b9dca5a0418211a906fe12bc78c18bb06bf6df729a815e2064a01b62065d00218c8017fb2325ba8ec1066836ffaa68147a0fdb74806e3729681b8dca3a05d2e0ca812e206dc5e94006dd81a3206ad9294186c06ad129d2a158836e152010db874806e1728ec1064943614ca0106db363b25681a6542190655328ec10b954280401720db9758045aea5d50e410670666bb06ce45b05cc8a9bbdd941b2b011e43a957ee067e018a606bd9fb01be352c0735b0067f84e93063e0186662e06ce01aac16616b591d16896a81e45a45bd952e8ec10ff28c42412276ec76206ca00b9eca6a04ea019fa060f01aa416a7e8b9fca6a07aff29a811d3ebb7f2a681edfb98a043b6592010ed8718065b6e8e8173700187a06ae018c18e806c88193446d0fed878043fb5d201163d8eb65a05d3618a810d85428041b3376701ee93e81855f84a01e019ec5a200ba765041aa31264660b700654270418e006be8187206ebcd06c89d82a59486411f2 (cond (Nat.blt j 18) 0x129ae52a836ea1e010a86428072ea19641013b418bf06aa51c41b39cb9543905b901b32066901be4cb9521905d941bb7064ff2e190e4142432100b9535072e54c6417e63e8cb9310904006fb93f41c63065e018e4061c8187006ec81b2c069f07e13fc294183c0dca8480596256fb29886416b00f7189a93e1fe8183806f91cd84ac68837261201060fc21a2063d468d4061944ac063084ba62a044a43f6e12014c007e1674d7fd46b506bf58c41923070e9df49e41be57f3201833301b270e706ecdfc49d8183124706ccc2c42dc5f4db09f7b29d0e41dbfec7a07b1d50e4100dca7404371d4a01001c34078161357e4e273063f5dddabc1bbf7ed0b8742804182c143801bac7ea26f060a81b204ef062d81afe4f1072dce6a426d061901a6e136177176063a8fb85e04c8183a27617e13112d167001c340618c1a6d060bc3f6e62010fdba880588c4cc18e7001cc4f085f424183e1e64be2a3060c0485ba64a0450fdb858040157c41c0183d0699c4bc18e317016f00dba94045c06a01832001b235fd16d1a7dbfec9a04006c1354e4062ac1af34e6063c44eca642907b2994e416a16771a00ae7bf76906ec400709c1a4182000dca84044c418a706bbc1caa060cc6ec1835068fc18ed06cbc1b3d070a85957d4372992014d7d89dc1a642aa6150a414b906eb52bdeec2c12dfe9908641 0x51d436e4ca0185db93a043b614a0106ac0dedfc98a043fb69a01015dc196906ccd3ec1be37650658419630659de7d7f1fe4183106acea16e4ec1a54b93b04e2178018837150a0125edaecb5a076bfa6281ecbf98b041aa3dafec5a07153a4ec10048836a15201465581aa50190db5428076bb25681b54c93b041aa1013b01bb4568064e0dd48455480567066ed7fc1d26067fc1c3f069ac193906c8c192378c95f0605660664eb06ecc19f5064dc1847ed7f5c0db953805db6e56810db954804036e55012a906ac4dc32550c641c9542190436d4ca01952c31b04990019508810a7542804a42fa7db95a0419e45bbcb53109048d470eda76804369d8a01daec98a04b7f200da8540402a14cc10036950a015e776a542a0436e9ca010ed762804035d890100eda74041bf1da5ec3b05ca94c681001ce3ba6c53b054ac1cea0678c1c23068bc18fd06b9c18e700db97404ba002dd944100ba65704032e95410097653054972ea59641063cc036e61810db8718049d02e01ae7065dd6ec036ea5414a606db81ce35dbe81b682375917367b6060a01bb606ea81a6a069981a6806990014c40c15b4a76dc5b06e9bb16c1cb95109043fae9e01eb9fc5b049642951b061ea592812cd0da8648076bae62810feda78043b69920166aa6db53a04087a642a0451060018e406ab81966072cd3c72ea54e41))) (cond (Nat.blt j 22) (cond (Nat.blt j 20) 0x1114b64c53b04bd088949190a4c6c101206ce81b3c00fc9550769bf16c1da6ec5b058cc3f6a1b716c107a766071c83b61920186db53a0400608c1ca307598036e610133f062881bb2424ecb865904193f2e19641061e01d650e300db870041bad074b83d836990a010fda6480520ef1b50da9648045947cbfb258e41b96c53b042bff14c424106ca43b76a7f16c1d86ec5b055ec1bf3001b7c06e897881a3667a076841a7a072e81ae6066d01b7e065f82e4e802e82ec19b27d0066c02fd5981c2e7b007d07ea6db95a041f9f07fa76b95b05f701ab434369d0a010a60a70da7608041a01b60061e81860063e01b2c06ca81b2e06ca03698820106be69ae14e810dc853805154db93a069d2e4ec13e0edfcbaa041bf03cfec035d51814363ead7ec95a041aee4364aa437a6b842a040075ac1c41bd6d019a606dc019700ab47206691100dc9840419a10b053706ffc1d7206985e84025d954107700a7544041d429d4ca0106fb029d082015fa638c95420904f81094372152011613b476b00c9755072e3e56c106b9c3fb2ea0174db93a050a03b5d0a01daec87a050222edfc97a04fb01abc001cae5a5065dc1b6100dcb9104036e548100dc95604181f065c01fc1a3a071e94981bee075841a30770065c819f6005321505284b00da87404196a36e56810630a85328057a50e04c82e32e148641 (cond (Nat.blt j 21) 0x51f40076c01b0ea818e5435076c81bfb670076e81a7d174068f4187d0738c1ca342e671420360001daf06b3a94342fe076c41bfa099bc5cc18ae060907c41aae06388df00076b81a84d4ea01db006fe41bfb63716b06aac1c7b0c1bf7682064f57c05bc18bf16940d8d30b800206fd9906ff81bfa076b41a45a91b1a071e98d81a26077dd8d41daf06fe1b70e9c18e2144b41b05bc186a063a81976073a81cbe072e01b7e18ec4775e1390682c1c41b7c061137001dec076b01a07a81b3b06fe45a4021d90410076426041cff4695d8cd8c84c81a2312e077d01dac06fd5864e9018bf0db8708044c04a41a04b85841866063981938065c81ce6072e81cb406de8014c40413ac6e400d7653044cc036e9c811002ea58012320690e887a962a058070ec0071c0ca08d84c8ff14e1506806dc01a87e3b5bf16c177f0ed642805936d4e81001bec628077a41d7f6c4f10f9d701c6c069f01da106fa8e06d9018aa073d0498de43fde06fa01fcb294a0192e5e1b95c53b07fb254e41062b8fd84e0ccaa36e5a810db9628043b6a1e0106c1ef061d8ec96a0403b14d41962c31b04be8006efc02ea1c4106f981be2075d5113243400cb865041c61075d81bbf06ce4187f0e55fd378067b41dbe5fc00cb95504032e54c136c0629c4d0182f062bc1caf06d8c3ec4d6a5ad4ec1a64b53b043f0b 0x418e15e7729531a04ee01d6047c0e87f2d86fc5b043f61ca01001daf441c81b35079884d8c00dba5504cf06880372e84187a542a07b2d50e41fcb5439046fda901838069a8ec80361c8813f5edfcb8a043fb5ca01fec5439075dbb16c1001da406700ba9570402ea5401060f9fb19f01e2306b806dc1db3067a82070e1fa8183c06ab908818e8327075b9af419ae006d81df6067f42806c0d82d5328ec106490196606d901d6206aa90edf88e9c0075fc1c6b3bf135067ed9e41d950a013702e0077e41abc1b3a98421904eddaa5abc1d2b008542604df41d6a065e90e90f50f0013312b0719c19f736d073dc1ab906adc1ab506acd9d57e59d01e3406cb41ce1138174641d6d06c8d59c183d0d75428041afc1a5cbae98b072ebe62c1344fcc9802ea15413270a854280402a1488100da850066150c641852931b05bac6982cc3b550a0100ed85404f122525fc9310906ebb262810f0d7eba5a052a80070e019e8079073a01aaa66666516528182e177060a81d6c5ea0a65428042941cb70ff00ba867051ec36e98a01078881caf06bc449c4a04994d41aeb0709c4841e3e1240f907698384388480036e94012f613c0ec130cb5431904029d89c1074b04c5afc193e074884985e84d2976e4e8100663e1d8f402ea54c1060941db40701f206d8c1c21070941f00edfcb5a075fb2d681)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x10b41aa76a854a0402e9d8010dba76804029d8881072fae9f256c1065cc5841c2d074b41be716953777016a5ac0a900ed874046e45e05e40077d42301d7106ccdbbd9cd1062cc2ac1ec4bc2c81cfd001d7c074e81d3667206cc818602290b6068881a3a0698831823c1db6065e819324b54e3001dfe074d41d396710b5069841b3106884183f228068e4329d0a01101a6e3e446f079b41d3606bc01e2f060cb2b6e5a8100db96204bd1388bcd39108c0079981a75071fc1a61224078801ae7074bc1cbb0729402ea5481060d8ff41afa062f81934064b818f8074981dba076a019f200a74330419b753f06cf402ea0881b85ca4b041ceb001dea06c0ad19bec1e65079841b28069c018361ff6fc071e81dfb068c0fadc6b887b542a0402d950c1076c01daa067d0329d4a01081c7d060bc18a706bcd19cdb0006c901d741fb078ec1a623a5066b01af0060a0fb528419e24a64a7001e76077942a1afd98daf81ea01ba06ddc1ab106a946881db7071ec7d47d01a7b00954200418b6065a02a550a013ea0db9428041d224360769019be27b2e50e41250b4e071d41aa30a872080436a1ca01daecb8a04400a8722043b69ca01001aa7071c41a713e2066dc02590c41b94c53b041b27a7db96a046ccef818ac070c01ba23a05b2416530a04eadca504281b94c31b040075d86a86f82a590a01 0x42994ca01072dc1cbb57276b853a04006cd47e36bfb1e814bdc76e95b04007cec02a1d0811ad067a41ca101d8c98c1e7b06967227506cd81d2006c808ed7e41d81f3b07c8c1bf20db7548048ec5d81bfb078ec193106cb41b2f06ccc1bb7503c43c81b292f8066fc19e7279071fc882936e4e81683fb59201183fb692011e2229071e2e9324ec1701d3f00cba750402e9d00106b066c532141e118c5c006cb81cf806fd01e34066e09c819e006ca01849b43a81efd26f079cd9a8d065c0192a06c981b2c06ec09906f4036a19010da7648041dac0da6538045e8e8891840d6532805bd47cb8531905100196a072901ca606176a853a04022d7eacba5319041ca174a532a04037a00cba87043594c601648531a05d294c681cba853905d2a14a811af185ba6c93b041c620718038ce22e001af93a41b177dfc95409040d6eb85a046070fae9724ec1b76c93b04d958e94b7b2be62c1d6eca5a040d6ec95a042e7f2550e410feba6807aff262810019306fb06ce018e4072d88b00075f4192f6fb06bb41cb706dbcd07bc82062fc8c08d018f36b45ed001e3d6fa06ba85a018e831d945b81ea306bb01cb606ad87c44b41ef107ae41ba86f91f907aec1cbe0e32af00cb857046d86dc2f41bffcb54219056c86e018e05b65b922952e070817a81ba0074ea9b6d5281075a42e86c6ea3256c1) (cond (Nat.blt j 25) 0x101ed81ba8075c81c6e07ab942722ec06dc9007ae01eb6068ca136e4a810a8740805106be007b306e941d6f449bc19e72ec741d77066fc1c6b07aacba41c2718476c07ad41a2f00d8742043b61d20137e13001ec01ba2075b03881fa7389b0b9419a8077d94aa9db6d6c10fe06fdd2ec4bc1a3712d01eb81c2206e801d6a309a819e22e76ae07bc59cc6a41c6607a98b901a28079e83801fa52e3066981df4fed7639075fb25a81d76ec3b041b12946b06a12dc4764068cc02590881524079c8361c82010ee0f501ea01b7a075901c6007a8062642be06d9036e5d20107aa41ea30688e936e4a810d8740806e4b0c6c106ba007a306dd46d81d3f073fc1f2c0789419b70a907ec01ea707a941e7f070fc1f760ed764804035d908100d76440435d902010d76418042bc35d042010065400042859074f1700a7640046067f419ffa4d762a04cbc36a1d201064f41bb3ecb953907f2e54e410e00f660007b06da01d3206cc89b41ee75b462b066a81c2e079b8196406d981bea0095327041cb12ab065fd4a76b93b048c41d386c7d47136bf2628106c7e7176bf2de8127d1b2201ce2072f091e8008b819a5064fc1be51a995fda4a046c06072f81ce07e41f6bb2de811e54019c00731ef06d801d2a070981e662a422b06688193c06ce01b3e06f882801f6507ac72fb262811fd4b2146969b725681 0x11148c1941af1069c41ebb07bdc029d09017ad1fea7db64a04cb0ae4ff41aa722e1fe001be4076b819a4064e01c3822d01fc41be3076b448c1fe806f2ad326067a41e37072a41ee9327081ef3069b4184192f0668c7e81c37007e919cfe8032e5941001ef26fa0f710c82192d4ec1070d6192e4ec11cc98506ba801fa064941c311f4014f01dae7ea06ef01da6072881ee20682a6320069901eb60fc07f84bfc19e2066981c3e07eac19fe2c3bc19f632329ba8c901ae844298029d91010a407bac3c9e8881e71c3b618a01101c30a86db5b061b6d52812f801f941bb7076843dc1fbc0632a12fa066f41e2b3b12ef064ae1f6e52814f0069b01eac12b13001f8c1849fc1bb5075fc19f706d06e8c58912ed01f881bb4075f81809f819f62fb070d81da60e700ba87004807c07b8dde81c7907ae4bdc1a3b07ab5db6e4e816e02fa06af9efcafcbc4032ea14107bd9bb41f226a45311ba06907eb43c41fb62f4066dc1e251282281270da862804036a1c813a9069972a190e414e85ac1b91bbd86ec3b046f12d407ba0bf52c06eb01d76071c81eb2609d8bc0212306223b068d87f007b9070b41bab075d57275067b4bc9ae41d7d067942f81c7107ac4bbc1a3307a943ac1fb02ee066c41dff0eda74804606fc019be065b018fe075a01c203bc4e44250ddc54c802590801068fc3f01e7f0fe123))))) (cond (Nat.blt j 39) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x45d81d6507bf41a7900197a38b075c01ab607c83b2e58e4126e1650a0a81833060c81cfb0729c19e9067941bf9006521007b6550a41072ec1d33074841a2b5a3068068a4600c532705cc14a81eb8079d8487db92a041ab70ac7e807ba41eaea70cac106fd81de8001baf475065cc4fc2824066fc1cb7b96c54b0402619041071fc5266073edcac1a2552506f9d4e0182a32a07ed0b9c02e58d41075981aac07bd90b81ef217f0097213042981d41f293387e20778c1cc1bf116e00da870045bc5d0006acc1eef16806ca4182753406f8c007ef41eba060981bf8077881cbe07bf8290b88cf01aa007bc84e01ffd33b067f81e6c06094c95db6e9681067847d8c801fe6281bed067b41dbfcba951904c80cd3f2ea5641cba5219041e7a73c44fad4c01c81b281f606ada1d294ac13282e742507c8cc9c7dbb7f2da811f764db93a047dc1d3b065ce1ea4ca8123aba9c53b0407fc12e07fcc1fbb072a81bee076e01bb82f30ba2f406eb81e6c07ac01cb407bd01e8ae0cc81a7607ba0cc419f40798819b80db9718041fbc1f9381a7922b00da8670451f6229064d01c60075c88d6d8f142c106be5c658c2810a871080407f606fa01db2072b81eee0742b232c069d08984a01fed07ed41ca406ec8bb42d0bb81ba8079f95c41eaa07ce5aec19b206f981c6a07edc1f7b079d81e6e86db93a04cbc5 (cond (Nat.blt j 28) 0x4dd2a1ad4ec137607bb49a19c800a0a580f0061c8cb88ec1ffd061c4dc4e8c8bc6919074a81f6a3a806bb01f3e0a1a4e9c1a6a07ae01a2e36d07ed4e583efb2e5464126e1a847b06a95ead8a54c68166837607be3b2d4c6416693a15ea27726b2a6062bc6df6bfb1a81da6fe5b041b21c64e53b041dac01344186b070ac5f520e93270748c1f633a107eb81bed53200dc986049f41f6c07da81ae60dc874804ff82e01c2b070bd0d8c184943c421b807bc41a7d0a00f200e0e6061a0c905e8f33a0fda748046c36bfb2281fecb9590402818640e21e61762c1be6277320073f01f3c37a06b80fe41c2a0a0ecde41a3c07aa81c200be0618c032ea441362070ac1a2b077f529cdcfb2ea564106ad075b40769bfb2a564133746e0dba6480699314ec1001ff510183e0bc181bfe17014be81cf607cd8dd01f6006ae82b50ac7801be02713f3070901bfa0b806bc0ce4183decb9659049e16bc1d01da123d07bc5d254ca815360b50fd1a50e4070901a24077d8db0016d081bbd4a30a0c8187207ef01c7f37606dc4187307b941f3b56206bad2898898c00078d81df6070b019a8060e818ec061c4dd4406dc01f7107ce01c6c06aa8016b425065dc4078d41df5070ac19a7060e418eb00cba6104186f37300ba942041c6706db41aa707cd4007e85088036e1c81065ed2881bb74fc5203d7f02370 0x107dfc1af90ed4321fc0718c00a0cc188187c10ddc187b071901e3637807bd02ac6b818c1bfe2af0fa338074d01f743b206bd81f68069901e41b746b30a1cceb1ed81e86841f303b1069d01ee2068e09b4283d26506ec01c625711fb3a30774655aa5a83a2feda959041ba106cbcd849c01f09c89cd936a4e81067b81f81dbc0028301ab0607c3dc1879335074c41f713af06bcc1f650a1c0eb81a7107afcdd0283a061e01841c393c9881c3f081c61069845f81e3307606eb4dd4ea5856e3a07b35eb5a537f27657566929e959e0adca88401e061e03d8cd0e261070f81801c381aa7c1d3007dc0eb81af207d90286f3ad069c01ebe073b075ea0af07c8040725a447c2b308784e88de41d68060c41b200e207d803c06f479001a9781bf94bf0a1b9d0f5061dcccceb01a6f07af435a306d0712b2349801c3d182b81f2b5e9061d8dd8ea1f068cc1ceb0a0e06fcdfc1aff060c0cf7fb14c64110ad01ea601b061d43cccc4b23e070ec40ac07bf41f295e7061d0dd01fac7a37469dc074b41f6d3ab06bbc1f610a1b0ea81a6d07aec1fb873a073a428362721e437f1be089bceb4eb89c0ebc182e06dcc2e02e9994acc9d09d49d95bc02836818740f233023d070e82ac1efc1e337e1bd1bc27107ca018733733a5701c341a66c1d2c07db0ea81aee07d801a302650a0d4286b7ae141b2837c33a)) (cond (Nat.blt j 30) 0x4c26b6f26f307a901e7c07790bf58d81d6406ad0f064eca14032e1541fcb853904cc08dc193b6eca6b542a041fa301307f84197c070f018b80728819a6071982879062dc1c2227c06a80fa4707ce01a7c079f086ee0778099c1e782f9632075801ab02c193718ce01ea800fcb850419a3075bc1faf060ec1f230a1d81d6506a95cbd1ac036e15010699bf214864106480cfcde69f72168100e065dc1c37060dc1eff062cc1c7d066841c610a1d018b206ff49dc1a7b3e4a86b95b041f32069d81e76fcb863905b9dfac1a7ff95310904196a3260db8538040241c3c065c81c32062b81a72079c81c78065f0183207be81a7c262f95431905184c8c0101c2600606ff40141c2a00407fa000c1fe900207fb800a0f46e0287d06d06c0629849018a53a136206988e94eec1a7e07bb0e07ec4188a3b7201fa826f0a0c41c6c2630bd0e807cb988440a100eda8504bbbfb699641104b854ae3aa2bb2ac1ec06ce01dec00283a0690628c484cfc507e949b01c692cdf828641b506a0a1e888bfb619641fcb9659044aff2e546414aa7ba3a66700030650fd061fccec6c4198707ea9b074dc1f773b5070ec3e41c212b206bec1b3143413b1270ae071947a03bc2d83a07f81f271eefcb96390400a0d051af0640630fb061f4ce41d3507dd4eccde0187c06ffcac01c65069941e3737907b07bd42b02 (cond (Nat.blt j 31) 0x107b881ce8067b028bf301af609efc773407af81e2633f678001e019e10728418fd0739c19eb072ac1ae14b20788cbac1fe907d8c18a107da41d71066f43733734060dc1bfb00c95350442b47fc001d81ca9066fc1c7f063ec28bc063e81c652bf06b8d0b01a81f7b075bc19bb074944c21ae54e8142cfc953190418b2001cc19bc071f018f8063dc1c6207298af01ae042906af01ebc0dc954806eb255281221076d036e90a011d0aa14681001b81db3066dc1c77063cc1dab07fae14ae46c1072f019e0072801ab60be223063c41c3c2b606ae908c1eb6061d81f3e066c87d0566d33307ac87f419a876a852a04abc1fbd3e162a851a05ed6e17246c1076b40069066c81c72063b81cb8066f028af071f01ab207ac819ae061c81f3a1f07af724077d940a0dd34a3077d02e87fcd9c18ed070e01dae1fc6682550ae46c16ff0095423041a62fc9421905db6d52813ba06e981b6c07881f89ef81ba4078c9d36d4e8107c96e9f252c1a7db84a04cc0eb80061066a81c6a063981cb0066d028a7071d01aaa07aa819a6061a81f321e87a76fd301cf0854b93b041b7b0085422041fb03b40a7620805ee98a1506817a7628540a041e33075fed53242c1b84c91b04dd58a104281068d3e5504241017071a819a00718018bc0a1f418bb07098a801aa43ed2c1f3c06a801ea00729819aa061801f28 0x1068841ce106bdc64e8078e5fc418b707dfc28f2077841932071f419f30c9847d8206cac8d498c19a73a376b07dbc1bb5779079a400ad067d81cb6064c81cfc068801ce006bd857e75819a6002b019f5072d41931073ec1930071ec1cbf2f506be5188b8019ff06bd53981e37101ef5062d41f7d074edab0306d09f98bfd5066941ffd23c0679d6b0bbd084189fd818c1def002ac19f4072d01930064bc1c7a072f8bd01af8461062d01f7c067c01b2823c23223b002a819f3072cc192f073e4192e071e41cbd2f306bdd180af818b307dec28ee076f419fd06bcc036e1d011ec4260a0e41ef23be07798282606bf01da207a8819ee00b865705e941fd38418220787632e2079f4b8419783e3078d4194c82012b97fe076d019ab2e43e428bc8bccb88ff0876a832a060cae42c10029019ed072b41929064a01c73072dcbb41af143a073cc19f706bb43d41de10a08418ad07dd428e8076dc1af7079f419e923a31e852f5ff9ae0026148c12bc065cc3b5d86013f71a62befc9521904fa81ba8076b8af01e3c06695536e0e81831b90b044234ba8c93b048c5daa0c681001f019e5072941921073ac19ef1018a507db428e0076bc1aef4b5065b0f969f6e16810098543041c41e6f0a1a01aaf06a063f81c69072b4b8c1ae743006b8c1ee307bbc1ebf3a9360001e41cac067881ca2063f81ae2))) (cond (Nat.blt j 35) (cond (Nat.blt j 33) 0x106574286e07899ffc19be06fb81ea00a4fc1ba007cb82c018620649c1eb407ac81ae03e076db53a057907a000e3073d81a2c073b0196806cb01f2c074c81a360a4a5607ca0ea4206c6e2060a41e7077e003882fc1cf5068ac1ceb0659d507c9cea01d71063ac1fb307cdcfcdf0a1c81d3106cac1f2b3f7068d429280689c1def06cfc1fa926900a654604182777d4419ba28283242e2750a4071907e0c072903b698a010a1fed9109069b6e1281a6d854a047df24f646c1ed8f95b041834f954309058a10c281002e019fd068841ce1063841fa906cd48fc193d2019b1077941ceb2c1efd37e0749c1a2b06c853c81e6307c841d6707afc1bf906efc2966079cc29d84201060c0307607de01e32066ec20780a2060d01bf206fd81c6a76e07a902a81ab20745b73b5002d819ff072fc193b074941a29062fc1fa70a3e81de906ca53bdc06698ffc00b50a18c1b32141de2073a019fe072f8193a201efa37b07ca92064e41ca42fe06c891ac1afe07bf81d24068981a284213a30ad066e42a0ee81c6876b531a07fb614e4107680037215813e1002c41ce4067e81cba064d8407bd8ddc1efe074801a2406be894eb078f1fd018ba07e8828f5077907d01efa067d81f2276e00cb755041e3506fc41bb707ffc1e6b3ed060a5dec1f41f7176706fcb7f95b04fecdf400ae067dc1cb7064cc1cfd (cond (Nat.blt j 34) 0x41a64062910a8c4281060a6e8f246c10018ba067e41863062d800fd077a819a62ab077e819a500b9856041ead064f9c902062e12d9f800077a019a40a5941de4069d83cc59402a1908101407dd910a3dc1a76060c81df626b077078e8287a066841fa600cb8750402e1cc810a5ac1fa000b87420428f27bd07dadc801c23061889b81eb707ac49ec1b7f74ba52a054c0029484c1832910b072ea442417fb0659694b246c1ba2c91b0418ac067c01a6b27764dba2a049dc8e00241f7700ba742041f3607db002e1d4010a4c81ee5076e41975077a48f81e2d0a1b4293600b86550418f807f811b01973076c81db400985330428e67b107d9c032e1dc10a39c1f3e7ea5260619dea0c9c1d018641f21f31f506fe32ea4c641079e48c41eff063f428731f50629019e826000dba8504bf89809a88f400ea068cc1cfd068bc1cf3065bc196e0789c1d3906ccc1cb93330a19c1a3d07ccc1894901b374a02028730a1c41e2b0a5901beb06fcc182406a07a9419e30cec01f2f5b82fe27a74a853a057a418661ed0618c00e8068b41a31073c4196d078942865074dc1a3b073ec1b3152218286f06fa41a01802871078a4182206784287807cc4ff41b3b077841ff523400a7642047f91dc30bea6db85a041ebb221003941a2a068b81cee065a81e220a1881d34068e01cf806cb93fc30a1b01be6 0x14f7060841f3206480197e068dc013c07f95d2e14e810a6e428e607ee01cc293913606ae018e22419680a0c019e4076c029a50640a0c802e1c4810738df06ad44c802ea14c137064a853a0418f71a23fb069dd0981f2ffec9519041cb4063e83b13caeb2592814e5004d428e60c19be2c1f7e739076a8297f07ed01a8297b07ec81b4293368282406c2001d8c9010a1c4283f0a2a41a77062c8306ac41aaf12c36b1b9063ccee01a7306288ded24c18ec2b9001fb20680a5e41fb0701fbc7819f3079d81de00a2f82826073c819ee060bc013200ba856041fb00660a5dc1a7407eb81a4292f07e981fba5819b90a5ec1ea2078b818af063b46d8df819c6a401950c0106ab4192e079ec1de57f40668c1965061f0182c0a2ec19720698819e86f786a954a0418e6068a81874072d81873001fab0660a4b01fa307edc1ffd077ec1df700a76330419b600a64310419b4079b41e29730a76b85b04ae428ac07dd1f00cba7005d06a9c4063a4183eecba91904d8018e5eca853904197b062c018bf061d1bbc28b3065a8012607e91f0a4941aa4077d019b02b50a5c41ff60a5f818f0077b81df007e99c0a5b41f20781fb000b974204297207decea8183f06994e0a2c4df4287b2818ee06285bb41874062f418e0241aa1cba843904db06a9db6e8e8100a86220418bb26e2a80b862a531a0402a10881)) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x428403ae540100e98510403ae1501101af63bb061e949bfa14864100feb850400a4a1e06bc419c2b0182c764121071e41c7b5b30a3ac2921062f418a8dbfc98a0403fa5541151f41f6d2e807dac1f3d7428b1064df25b94ec15294fcb7c964a05487b2544241001cad063dcfd0487257a4ec1079995e418f8066c418fa0689c1cf6ec864390437218a01005bc5b029b60a20a1cc1c419f43b906ef4283b079a5d07ab428ed1b340196e52607adc1e2106aecf3818f3068ec90819ab0678c18f40689019ae0a3dc1c7173a141926062941923064f418a6005b819f352506ae81e2007ad81eac0a3b06c81e68069941a660c18f3063d020678018e5062c028e0062bc1cf2001c71071e4307cac18a3062bc193b0648418a40019f106ae0283807999a07aa828ea06f801dbe064959f01a3c0699c90eb071e3fa54864107ca418a10608a15324ec1064e019a3dcfe98a06db721681005901e61069067b0ec428335429ae07a0a1ac7181a3306ed53f82920eda7659041ab207a9028e406ec01db6076e000000bc1181a38060981a3e068fc1a350628002dd9081064bc1ae007fb0196706ae8ba003729d8152d0609ca8c013f0640679ceb01bb04f906ed81f3807cd019660608c006484197f068e0013d0620a0b01fb22c19e6065a819e50a69dd8530a0c8ea81cc1fa6241bae0a19018e40818f9 0x1008bb6e7f16c1008b01c29008ac1c2e008a81c67008a09a802280798c022707ab0022607afc022507bd8022407c940220061f801ffed9543904022007ce401ff07da801fe07dc401fd07df001f9ed952190401f707ecc01f907fe001f80a094012e0feda8804012c5a4004ad994012a521004a418ba004a0cdc01276e20049998401e9060a8012400feda604012200feda40401e6069b001e600feb950401e400eba910401e45ba0078c036ea4410078089001ba1fc006f8032e61c1006f11a001b87ec006d802e5d4810029f54ad0029f4538006cc02e61081006c02b001b000b98220401ad7f700293e07a00293d069bc00a4f4024c85410028265e60800829ee078d41a630a1ec01a656b079d029ab060b19b01b7a073b81e60078982936070981d640a1b9dc5f8801a71a556a079cc29aa0a6b01a2d0d78c500a98530419ad7fd66a06de81cec078f81e240a4d01c2407588286c76f7e0001ef10a8a95a01da106c842e1cc60106de01c3a078f0056607ffc18a3071e41e3b06ddc1b750ec9858041826a985219041ebf0a3fc017f0a6fc2e818c290286e0689c29e952307b801e7c077e01df406fd81d4fb002e595410a3fc1bef0a1f5306be53d99c1a80dc4b8c18bc069eeddb216c1081a7306be8efc187e178063ed4a83fc1f762a61212ef2e632a321005f01af767e06ad41fe5) (cond (Nat.blt j 38) 0x10a4f0297e0a6a01fa60a7818bc2a750b431f070a100a01829e847f85b962a041d310639658a8c6c1fea3209045073b4287584db62a046002a7006c981b2707ccc29a307e8429bb62a0a9a839c1e21060c81f418ad0a6ddab41b2c061d428f7078942e41db30a7c429ef062c2135d4a8100a31030418f10a1c75d7a8ec1073a2d8b286c107874db62a04006ba41f7b0a6d41b7b0a162407cb42a6406c801b25068e9ba429bd077ec1dc18a76a7975a63b04186e07be01efa077fadf2996810a7a428e774ba62a04007ddc29b11c1f290a5e42a60401bf706fb4293b87b962a04182c6710a6b018e80629400a9901afa0a4ac1afb07ba402e1950107c9829680a5d97f41e68072b81f787e606bf829b8070b8d06fc81bf00a4e002e59501061a1f9d3dc1ae80a295fa81a4a061a418a7063959d19b800a4983ec2e41ae006bdc2a6107dc81f24079997ec1f6606be429ac0a5d029660ac0b27fe6b30af101f3207b901cac07dd8506bec292a06bf029b6064cc1af82c1bf07e9077d81afd0a4d829e2ec96219059b1d2e58a81063899b47001e315f87fb07c8429630a8f81aae06bc41d7b0a78c1df16e662607cf41cb30a3dc1aed638069c838c1bed06fa4182b06ac18ed8f81bf3002a7907b801aee0a4980235376008d1fcc016b23322e061880233666008c81ba1008c41be0008c36e7f96c1 0x41fac1a00a3f01cfc0af069c99abb2a19641062ccde41d6b0a7ac2d029210ab996b819e2ecb765904293e120182876fe53109041de94aa0a7f40dc9fe5b04b9ea3725a8106dc800829f9479077d41c6b0c0075b01e26cb6e53b0429f5071a69f190a8106db8b8cb840079ec1aa236d0028f00a9942a6336e06a8418a80002e150c1cb854390402e551c10a3b01cec0039c1b2706cf81eb166206d801c43cc706c07ca5a841b317630f70a8b43902061c01c81b370639018650658c182c0198402990cc107def72990e4107ab81b81f680a9fc2aa572d07d061882dc1829063f01960063f818e106c06b0fc078d81c680619c2c8182cfc964390429eb061a81fed0fc97280418e3001b2107d9429a70a6d41fb30a7b58f02aa206ce0384296906ce5f0875328041b33101d853d40a29258b286c10ec965804a141c2e018e01f610a9e01dab1829f10e2078bc28fb0ab0719d607cb40681b2f6370a9f429721802a58cc10a3e41f2b07194007eb029e66350a9ec02a588c16c1a6a0619418ac001f3c0a9cc1b2f076981da80a7b029f8078a81e2e0a6061f9ad8054293f07cec2a7206cb8584b962a0429ea0a7d81e28078b0290187c6b4001af54c2a7606cb0293d06cb41fa70a7858c01e7b0a9c027818a86a406ba018610bc0b65dacc187b078ac29f7601da706b001af407ce12677070c81b27)))) (cond (Nat.blt j 46) (cond (Nat.blt j 42) (cond (Nat.blt j 40) 0x659314ac10aa98287406b429531a042a61a8b942a040077ec2a6d4293e5213a5c841dfd12907b8c2f82aa371a9e58b146c1065c15fc00a5a42963063ed4f01f6300eba85041cc1aac3be075883d41db20a8c83e81df80a9a81ff21e606ae03bc3ec4841b7d1620f200ba9630418f80acf9312c00feba407f69d96413741233908c36a1c2010da871805385a85be41eb9079fc1eb1063feb530904369c820100feca4043a43077c95f82a780ea6428059ec0125064c41ae5ea6fc5b0402a589810a8b03c61d2e4ac10a9cd6b59de9ed90a815a7579daecb6a0400ff0a4c81d320ea0aaf403b6a0414b6343802a6feafec8a041de807cb8c9000a4bceac1d2f0e2075fc29ff0e7077942a370bb0a5a44c029230aae84bc2fc18e606bc8b0a9b42a6b0a99c1de70b1076ac1da1254ca813f23220fea74804be82ac1f2b6691c18bb4b2a7ecb6a0403fb1541fec5109043c428a6b62c51b041d69a4db62a0401220b62fe2fda7dc96a041c7e4140a28800a4ac2925062f53f81fb51a9074942e01a7b075d42cc2f84942d41e750a8742805b819981937064c023675774a8568077d028a8001fb31a70a48c1d230b6069e59c418bb0fe0af0a3dc296530800fec51042c6a3b2da811029fb00a872406a2d90a81077bd590287f001d6e0a7b84881dfc829531a055d45562074f41a6500d069982af9 (cond (Nat.blt j 41) 0x400a4b81b62301b630a8c03901be91a507fc8283e0aeac880283a075c2e372568106e9828e10abac46ac0a3c41ba2ec54219041c390659c28b80fdc548041af8069e01af500292a07a802ab20a99029a00a8b01c3b064901bf506bd01bb4070e01c6706be0dc4006cf8ba8282f064abb254c6415bf068b81e3e079801ae406bc82ab00ab981a7f06df41ee262a931a041974070d437298a010659d92a4c681426069982e19060106f9c1f7a0003254c81079c803b255410a484006eec5d4036ea1016ec00dba8204192b076884ff6a7b16c1eda95390428fc079b000a0ac7fc5ec4ac1bb617207dd429bd0a5ec1d7b13413312e127077ac1af10a9ac2acc07dfc1d7f0a5c5c8cdd81c6a125123064a5a98182037700a97220402a5d0811dcd41e310aaddaec19a50c28f9ec53109041e685290a9f000c4ec18e2066c8dd41e9b842a6f00d8724040073bc1cf35ba6a787b642a041ea20a9e000778c2a630c18a40087424041cf00a9d948c1ea05ea6a4001de10a8bc1e213720a3c5a8c1cef36e3fc36f13a7ba002970075c048c1de00a9804a01e260a9e028201f406b983f04a429aa1710a6c828640aa905c04801f7c064a0e13f062c7fb14864100fec5304190a6731316ab06907398506b00a8744041ebd0aed82aa90a84108042ce1254c68121a9c29310029fc4f30fe7260788a59314ec1 0x11650fe0708d542806e068c8607fa8287826c0a2f02afc1bf0af948e8507ef81daa06a0aa8802ea19810acd81b780a2cc1fb323d06df1f0aaf4296f6c1be00a3ec2b250c1c7906ef01c74066881c73a86c53b041c6206cc01b7406acc00a5b41ebb0abb42a7f0a6ec2a67071d8193f070c01b2f06fbc1c73072881b33066801ab10029ba0a9985843e81bff450901a81a2e00c853305107f9428732670af8002e19441065e4196f6fc2f1070941ab31c1aef0aba8273506ce01bec068d4e071fc1a2f06890197d001c2c06af98847318982aaf07c8c1b29db6fe5b043a01e2011ca4036e9901a64b63b04007ea41fad065d819aa003c81fbe06ffdbd819697ad06fdc6f05b01f02a6e0aee46068b81ab9b86c53b0460aaa41eaf07aac1efd0abe5bdc1f231fe06bb9bf5bfae325928172700ec963047e81a26e96fe5b0429340029ad0ed06fc8fdc286723b06cb41be12403254cc10dba86804293d06bd4013100ba852042a350e9641fb50a29c2ae70aeb802e1d44106fb46a419690a1882baf4c1b6307fe81cb407e881b6640a06abc300ec957041d67075a419f30688c1aa20c1af1002a3212d0e60aeb560a1801beb1a70a2902ae407ec9106d841ff8072c8196707e801b6438806ab4287c0aa9888829300cafc1a2206a841bba081abe064a81ab106be899828e41c0079c41c610a48c1ae3)) (cond (Nat.blt j 44) (cond (Nat.blt j 43) 0x41d320aa0a0981a6e0a2d0aa08906d02ab65ad1b81360b08418933c37f573e081bcd0a8a10855aca800079cc1b79079d41f650abcc1a750b0d02a7b73f06c801a42b612660aafdd95dc960a7fc00a098282a074c08886c82ab4066e42bff07fe01de400ba86304b2bb3fe281e710abc47073c1ccc1cf3073b436e9c2010dba7180418a407abf6e3f96c100a87020402a1c4810ace81f7807cf81f2c62812436423f23d73e27a001e6b2220ac8c2a310a7dd9e29ee192811b30a9c81f2e079b292e18a810f60acc41f690019af1ab063675073a829f4001b6d0690a5fc012c07c0698140a2989e82bf354207fb01db8071841b6c1a90610a5f99cdad429f253d001ffd0748c1ec1ff70a2949e419ac0afc81c3026706689cbc1c380c1a6700db864041b6a76406cf1f6716390a7c0186253b3f127001d998cd94d8e01f370a7bc2af50e0001e01ff4070b47c86882c828a22760a3982b2607ff82bef064cc1d223fa7e31b6098102aa85a262d0aa001ffd0748498e9f6e1a81069886cc1b667606f56d9b5b8029ec537001aec55a0aaac2aa507985cf99a58a82a670a7ac2842a29ee59281002a6f16a12307307fbc2bea3019a407fe41c280a78da42d181cef073f5ce9dd597be065e9c9d4ba1d2a4ec187a931a041e7106fd42abb0aff0024c40c16fc282b282ac3e7642a91b0400a6f82a6a 0x10798c2a6372306ab428f30a38419f91c1ab5075cc28ef00db855041e24077e029ea07ce0029d89010ad8c3070d81c2d0ade692e1ca8100b077b41c7b0ac8c1eaf067d52cc2e03a0296b0a5b41e3907f8c1c29a4b532a05bb10c82b760a6800241deb071e42b2107ab47c01e3d0a8f428ed0b0e82c2a5606fa0a2ec19f34b10a0cc1b3a6ad465060b829e76f02216747622241ee1bb16c10feb878048ac20a5f41c306e9481fbf002b780adc81efa070ce93614a810a69f617a4ec1003077941c730a4ac2b6b0a39c19ed3fe0e9070b0032548c10add01eee002ab71b216b0b0c828e52b90bb0a0dc1a4283948306eac20a8c5b6b20a0ac78419e20a6d41f250028380a0f01d620a1802c310748de8d989cfdde07dd6e9ce42c800aad46c019d000ba857045a0283a0758029260ad982e1bc828e22b62321e20ab916ec79859019e90a0f82c2f1e500ba95105ab8ef02a2d073f58fc18b60abb47d01bad2e0242b7106eb01b3f06cf9dfc2b397a4081d2357806cc90b98acab4b881b6506df000a2d829ba00c95370489c1ba709cd02a19981b6b06c981f6906a889d9fb09d406fe0da83280436a10a0153dcba8319041b6006ea3254c4241002c261bc3b40a0c41d370a0d440a6cc272e6f976d53a072ec00a3f02b3c0a2e019a90a174a952a041bfc0ad940073e15b508d92a14a81004e8282c) (cond (Nat.blt j 45) 0x42a7936a0a3d42c66074e41b270769d1d829290b1d9ac01b6506dd81d6b06bac2994c201078ebfa54c241002062078901cb20a5a82baa0ace81ee6229079d82a767360a4982c730b18d5e5ccc28f40b1942b32068b13a819b707699ded1f8186706ba08f48e81b730bc0a880181b70999d071ac29b806d72407fe800610ca764804300cba77041e21072bc29670ae9c2b3707b8c8981e730a9cdccc28f1068a41f2d38e881b640748c19f4066d0601e078801cae0a5982ba60acd81ee2225079c82a72732068a029d902015743429b507fcc1fe90aea4c3a006d88806ad1c904073e81b2d07486e0b246c153ea4db82a048d80681dfc072a829620ae881a2407ca08a81e6023207cc08b029b20ae982c3b57172b0acc81ebe0a3b08f5dcc03724d81234a4dc32a0540a6c81860d85ec3b0429f5073f40581a2007cb01f24077e01ca60acb81eba1fd079a82a6a0a4f82b7e070a82af20a3a01d029f22b695ec92a0419aa073ec8e40324c8413829aeb85ec3b040481df4072882b2a07ad87e41e660a9981c260abb828e4067f01d76078a01c000a9ed1077cc1ca10aca41eb51f8079942a653e70a3842c32074941af3075cc1d2e0a3d42c340ac8419fb4b90c032d4cc107aa02a81ab60789829ec1c2b7c070e41d3b067fc1fe82b26f24380a69800a9e4f077c41c7f0a4dc2b770ac9c1eb31f6 0x1073ac29a30af8c1eff2625292e14a812faec8521904bee9b72168100a077078e41ce70adbc1efb23e07aac2aab0a5fc2bbf0b1e16b9da029250a49cdf1bfc0369910177508f10bd82c3706dec1b24074e96815e15fddd80075078dc1ce507acc2939068fc2be10da4208041c7d0a0b01d7e001e350738c2ca20a5ec2bbb0a79c2b6b07bdc8e8ca4b752a04bc81e6c0041c1c41e33073842b6907bd48e01ea50aa941c650acb41eaf0a4d42ca00b1c96a1d8828ff3760b0b90cc187587db85a04ecc03721d810a8bcf841b7406bf55d41d333752686f757157776f00406e078c01cbe0a5d82bb607ab029320b1bd695cfc2b6607bc829200a8b15d0206cd8dd0edc99c1a237a7001b42b6507bc429272790ec073078bc1cbd0a5d42bb50a3f42c6e075841b2f076bc29312340a3fc1a37076c41a220fa6b8141bbd071d82ba306de02bb907ee460dc8728041d6a0a1f8183d001ac1e2d072ec29730aecc2b6307bbc8c81e7f0a3ec2c6c074fc1b2d076b4292f068d4e6692870fecb480450e9070067fc3de9ee54a8106ee41c720adfc1b740aed42bb307ed692e54a81068a6d321ca810759418380a1e40189066078a01cb60acf81eea22d079e82a7a36b0a3d82c67074e81b28076a11dc292a0b1dc1b77075b01aec075b81d6f078f02b66075c40105201941e27072d42b3d07ba48b01e79))) (cond (Nat.blt j 49) (cond (Nat.blt j 47) 0x132e069f419c1cb70afe8008a3ca982b42ba50a4fdd077c41e6f073f41801ebb0a4f42cae076841b6f077bc1daa06eb4cbc1ba14b54c80afe4038a942b0ec42ba40a4f02cad076801b6e077b92f4a0a4f9c077c01e6e073f1f07ae81881da90a6d02bf4069d81ea8081bac06e94cb81caf541bb0501ba0002ac1e6d073ec296f07ba480a9acfc0d2a407ad4a99e3b00ae8c293b0b2b01d7f06db41ded4bc076c4293d6c1def0a6cc2bf307cbc9c81ebf07cb4706ec01d6f0abecdf460aff42bf774b532a041f7e0a8b01efacb5e93b041efb062addc2936d4a8137d06de2d4b246c1002981e68073d81ee40a5a81a7052e072bc29fc076c1da0283e002941e67073d41ee3082a6560ea82b7d0a4d42ca6075e41b670779d2d81dab0abbc29690b2d01a6f4c1e7f0afc41d30072b829e90170a43a90adf029340b2941d7806d981de64b5076a802e994c1079941cf307ac5907c9c2b3964b853a041bf05a90abd02a3e0a8f01ba7cb6e95b041e7d077a5da02b6106dc2db214e8101507f3a40addc292f0b2801d7306d841de14b007c8c206fb5cd02a3b0ad843001f96d41e60073b9107ab1da0e8c2b760a4b82c7f075c81b60077812bc1da40aba01d7b0a5881f22069a08da6e95b0430afa41ca6ec85319041a6b14bf80381ece802b730a4ac2c7c075bc1b3d076f52b01da10ab951075e01e3d (cond (Nat.blt j 48) 0x10c183e00d7c1c46bc18ae0798c1ba3001b01cc1e6e6a76aa6a801607240191706b0085435069ee15281071dc1c630ace4ec82bff664079ada9c060f34184021d4cc17e71aa00b7544041db100ba751042baf3ae7254280032fc0052eb0066c1f2800a681f3900a0acd0029d009543304021b2e7007062072980242c6300a1429f800b2ff00f29cb0039007cac0382bb200e07ccc03429b800c0a7ec02cc940282d200090b4840201d3e008181dbc0081402995101008402a610082af00b072f40281d3800a0addc0242b780080af840202c3800a07cac024292a0080a4ac01c292c0060a4b401429b60040a7a400c2cf30020b3d000ba0b2ec2bb2079f01dae0a5a81f3e074a81b7c0b3a429f20a788297e07be01dfc0b0882a2e07006d07ba0d0775e007fd02aaa0a9e82a760a9d036e8ca015e006ef81e2107acc40b0941a02b23076deeb1d4e81bac853a041eaf06e981b65061ad78400b60aeb81f3a079e01d260a5e895bc0a9c82ce706907b901b01ef40a9d96f41bbb077fb21ba56c107abc1eb30b39029ed0a65108042ab00a9b829640b2d41da806dd81df6076c41a7e0a8b10add46810dc8648042b2e07a981dbfb4c853a041b3f0accf73fa1e8107bd3a1be56c1001842b8ecc2ba60a4f82caf076881b70077c12fc1e70073f829b60afd8297207cc89d41a78076d02af80c2 0x42d7d7abfe83209041870061cf153a0ec1061cc00b30720ae0af07c0b806f0b4b94b12ac1877061ac1879a76b94b0418ba0ae8000b00a307acc18a8475368001d42b829c1e42bc1eb076b0aeb81e685ba0cda1a81de01c79777002801b82c02a81d01b42c42981cc1e41fc1e01e280748c1f6776a771078f0ad4507da418ee42407a8c1bf80799c1afb073c01a6700a54330437290a0106fcc1bfd074d5dc0283d36506fb01c760abb41be4ca4e93b046001f028c2b01bc1d42882981c02a41ec2a01d01f6541a00ba64704036e98013602c976b078881e36073f5a76400a5420041f60069a81e3e76876b141ce9067e41b2c0ae881bee06fe01d30079f01ea64a20a0e0d801be7071c42ae806efc186ed7eca5a04186b6b3dbfec5a0403729581061941860001a42882a41b428dcfc1ea476076dba4a04036e950133a06199da9ddc1868769071ac007c0750a60cc19000ba7450436ba01d06f1096a2062f9106fa0007c0a06ba00ba762041e7d06edc1df5001c01841c41cc1c819c1981dd70751877fa0ae902b6a25faccb90a9d86810a38c28a37ec42a760a0468c1e2e0654208041ca7330077cbb614c641465001e41801ac1c81b01b9a07100a7422040299080128c07cb41c612471360c2b7d0ad8e90ae46c17e33266b106ff4283c01c06e06fcba4219041a3400ba7470402950881)) (cond (Nat.blt j 51) (cond (Nat.blt j 50) 0x418ae181db3141ce472e066ec1c3a0af8c187a061901c2e063ad5841cf7a7dc95a042960073c02ba89543109041cfd628310a0400ed0ba0b40f2062f86e81e7e003d02b039c2c83b02e43d47071c428880a2d02cea7af0b3902ce01a2063bdfa76d95b042bbd3a40a2079ac18bc66076da84a041cea46f002f02a02d42a43c44071b81fc507e841b6c0a2c42ce77acd86e95b0428f80a3d98f42ce0079a29f618a813a0002cc2a43942bc3a03b82982b82d03a43842f02c8bc01e63074f81fa2701eeaa86b94b0453e40a3c5eb028790db7618041c6e0b3881eea0a3d01e6346b079a9ed02bfe07ab002e1c8810aed428f1a7b852a042cba002902803983802bc2a82dc2b838c3a9b5c1ee54ff07a801e3e074e41f7d07a7a7079c81ead062dc2b6328bac02150cc137054187e062fca501e3f072b508c50aee82bb2201fac12b062a90902a7053aa7b542a0418a7073cc2cbb0b2dc1ff30abc5cad4c681070a02bf8b76c84b0400b207a91bf9ba9ac1eb1bf1da94ca8162a431a042cb8002882ec2f81e029c2c82d02e02dc1f02e8298b8c1e36ed85439041c42b3a39df81e69481ebc4f634da01876062dc036a15812c1ca4062b4dc81e6f25dd82bb10aea4182a062c40369d801079b42b6a0a1a82868372076bc182c0abebfa50864152f854e93b041fe607ee0187edafe85a069ae0ca81 0x44901ac1f34071f41eac036ffa5e81066902b72c74e93b04012112c12b1350f51281277018fe07ff01c7006707fa8607f901d28071d802dd888107cd42c670fdb62806db1d5281077a01fe3072e8371d8a01065f9bd001271260fd0f35c18f907bbc18819ed52c0bd071c42f802e9d9c1004944903f84803c44a83a04895063dc1ff5073c41c690600affc2bf74c1878071941fbd070f81ba8062b81cb6301eb6728431a048c421c5074a818fe4f4062c0efc01221230fe0f90ef0fb0ec073bcecc18f50aeec1cb5073e9baae3b256813be3bddaeb87a04187e061d4b061ec2c6b004803ec3b038c3fc3e02b320b3f01ba30087213055dc18f107fbc1ceb1a600c9315069b6e0a8176db82a041d2607488edcee01dbe0749418a8063d01caf061c29d2d4ec1071802c65003883e83dc48438c2f43843e048c3e550afd08070e8a070f81c330628c1cab07ec818ec0054217040150c4410ac81bd02c6200d75440440a39428e3cb84319041ca3073fddb6e12813b1061c81c3a0729c1ca8003bc3b43c43cc39c3843d03ec2f42dc2afc0b1881876182cb61018e60739cf0afba9ae1528107eac1c3c0af941866063b558c1eab10296318eb82baba6db83a041d20002e82f43902c03a83b03c42f82d0c0b7f81c760a2e419f3068ad581ed018e707ea41c2a0a70b3bc1d3f06dd01cfa073e493a1) (cond (Nat.blt j 52) 0x1072d01f2d060e01dfd07dcc1d3eb7dca5a041cab005284f3aa150e4100312c13a0b600212f13937601013f3c5ac4e05c44dc4b84b44f84d8c073c029330b5a42066b81f63072b81caa06eec1ea4074f8ad41dab0abb42cfb076b41efe07bbc03c716d16a13709dfc2c64060b5e9c1835072a40384fc4acd16b16213516c164169136060b029310a8bc1f28066b12b43062f07fc2d61081bec1e007dbc2839072a00242976078a8fe01925004a4413d16a1671340a8b419aa0b0e4197d07cbc1832072980084a01dff00912f074980210a80204b0193900712b060840184a81db9007127201f2d00712c13f954ec3b040144a84f41be400413b13c07bdc00c4882bb9002163127076c0013913613213413e1310fc162138074069071f41d250c2c330b0ac1815067062b01eea0b4c42d2d071e41ff1071c89987bc035d0901063842926073a566c1d3e075841901ceb3f4071f4012c13713612d12312f13a120067064a41c81ff507bfc2ccfc8c0a3ac2067f54f03b41d277740ee063f5de5cb01932062e42ba10b2941caf004d84b04e44d44fc3fc4b8b0a3a8198192807bf95f41c42c01f3c07fbbb25086410adfc1d310b0cc62ad57307bdaeb1d5281bac854a041fed072cc20ea0748d5f81cab0b284012313213112d0fb062064902822071d803a5d54107fb41f3b0ee0b1f41ce20c0132 0x10040c5b08852c31b0400d7074b000c1a018c1bad0031a307e980086881bb600416b17e072f400c680032615810018c5a1164816316906240180184b3c5d05d8a7c5f4286b101d3d074c45197e81862075a030b1f42c6d0ed063b8036ea18107cc4193b005d0f1859c5841801845bc9218745ec598e7803b254810a1a01d3a074bbb2150e410dc852804183d0758ddb72168143107cf4183507cd8186e074c0193f5f2064f40085d984b800207cc80085d01f76004cc60c5b05c04e85955584e44fc5cd8444f819b44ea06cb41db606fe41f69))))))

theorem ok : empty (outer blk 53 700 54 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 53 700 54 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v310 : CC8.value h 310 = h 1 3 6 := CC8.value_turn h 1 3 6
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
        exists_eq_left, v18]
      cases h 0 1 2 <;> cases h 2 3 4 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 0 1 2 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v310]
      cases h 1 3 6 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,true)],[(18,true)],[(564,true)],[(310,false)]]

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
  (cond (Nat.blt j 27) (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x113d00fdcb404013b00fdcb204013913800edcb404013600edba504013400edba304013300dcba604013100dcba404012f00dcba204012c00edb9704012a00edb9504012900dcb9604012700dcb9404012400edb8504012300dcb8604012100dcb760400b400d98750400b200d98730400b000d98710400ae00c98730400ac00b98750400aa00b98730400a800b98710400a600a98750400a400a98730400ec00edb65040540326184101300b98650404402a6194100f00a98630403402a6184100d00b976104007700d876304007500b876304007300b876104007100a876104006f06c009876504006d06a0098763040068009875504006900876550400670087653040062009874504006000987370400a000b432404007e00a432404007c00a432004007a00943240400780094320040076008432404007400843200400720074324040070007432204006e006432204006c006432004006a005432404006800543220400660054320040000001f040261c54100000003c1008761304006100c63150407c0298c54101d00a63130406c0298c44101900963150405c0258c4c101500863130404c0194c5c101100653120403c0190c5c100d00643120402c0190c401009006321104010010c85810000002fc1004320204000000cf04018c40c10000002bc10042102040000009f04000023c1 (cond (Nat.blt j 2) 0x1270a96310904026e1be98631090402720fdcba80402700fdcb9804026e0dcba9804026c0fdcb8804026a0dcba880402680dcb9880402660fdcb780402640dcba780402620dcb9780402600dcb87804023e0fdcb6804023c0dcba6804023a0fdcb580402380dcb9580402360dcb8580402340dcb7580402320dcb6580402300fdcb4804022e0dcba4804022c0dcb94804022a0dcb8480402280dcb7480402260dcb6480402240dcb5480402220dcba380402200dcb8380401fe0dcb8280401fc0dcb4280401f10db43280401ef0da43280401ed0ba43280401eb0d943280401e90b943280401e70a943280401e50d843280401e30b843280401e10a843280401bf09843280401bd0d743280401bb0b743280401b90a743280401b708743280401b50a643280401b308643280401b107643280401af0b543280401ad0a543280401ab09543280401a908543280401a707543280401a506543280401a30b432080401a10a4320804017f094320804017d084320804017b0743208040179054320804017d0a9210804017b0d821080401790b82108040177098210804017508721080401730b521080401710a5210804016f095210804016d085210804016b0b421080401690a421080401670942108040165084210804016307421080401610542108040084d0013e138043210804013e00fedb5040 0x403a436233f9876319040270edc531904033b98743190402ee986431904026aedca21904037fedb721904023d37dedb621904023beda6219040239dca6219040237cba62190402352e0a98621904023332c329987621904023aedc521904032598742190402b8986421904022cfec321904022afea3219040228fca3219040226eca3219040224cb93219040222a983219040220cb732190401fea9732190401fcfe632190401fafc632190401f8ec632190401f6cb632190401f4fa632190401f2ea632190401f0da632190401eeca632190401ecba632190401eaa9632190401e827298632190401e6fe532190401e4fc532190401e2ec532190401e0cb532190401bef9532190401bce9532190401bac9532190401b8a9532190401b698532190401b4f6532190401b2e6532190401b0c6532190401aea6532190402ebedba9090402e9fedb6090401b0edca6090402e5edba60904027c279d98760904027a277a9876090402bfedb950904027627398765090401a4fedc1090401a2edca1090401a0edc910904017eedc61090402b3edb61090401fca9861090402682659876109040176edc51090402abedb510904023f98751090402a2fe631090402a0ed6310904027efc6310904027cec6310904027acb63109040278fa63109040276ea63109040274ca63109040272c963109040)) (cond (Nat.blt j 4) 0x1012efb6dd96410109bfa5d964101093b25d96410108b2e5d964101082ea5d9641011abb21d9641011a32e1d96410119b2a1d964101192ea1d9641011890ffe61d9641011810f7a61d9641010f90ef661d9641010f10e7261d9641010e90dee61d964100da3b7299241010d90cf661d9241010d10c6a61d9241010bea61d524100f8aa6195241010b90ae61d95241011cfb6ea4e41011c7b6e94e4101096a61d4e4100cdbb7290e4101086a61d0e4100ccbb7190e410119fb6d90e4100ec2a6190e410118fb6d50e4100fde61d50e4100fd6a61d0a41010f7fb6e464100c93b72a4641010e7b6ea4641010dffb6d864100bfbb7298641010cfb6e9864100bebb7218641010bfb6e1864100f9b2e1d864100f90f87a61d864100f88eff661d864100f80ef7261d864100ef8eeea61d864100bb3fb71464101087fb6d464100ba3b729464100b9bb725464100fefb6e5464100ec8ebe61d9464100ec0eb661d9064100afbb728c64100fcfb6e8c64100aebb724c64100fbfb6e4c64100fb7b6dcc64100e86a61cc64100f93fb18c64100f88ac3b718c64100f80f97b6d8c64100efbfa98c64100ef3b698c64100eebf298c64100ee3b298c64100edb7298c64100ed32e98c64100ecbb258c64100ec32e58c64100ebbb218c64100eb32e18c64100eabaa18c64100ea2ea18c64100e98bdaa618c641 (cond (Nat.blt j 5) 0x1012b1cca986c1012a94ca986c10178a18e946c101298ca9d8681016f98ea5468101288ca994681016e98e90c681011f94ca586c1015d15c61da546c1015be1d2546c10148a192546c1015ae1ce546c1016b93fa18e546c1011c53f218a546c1011c20ca546c1011b9cca546c1011b18ca546c1013d21924c6c1011a0ca1d4681011994c9d86c1014e661e842c1015fe62884281015f612884281015ed528842810139a186542c1015d18c6542c10138a192442c1014ae1e54c281014a61e544281015bdd2484281015b552484281015ad5208428101598c5944281015a7fb6ea6410159ffb6e9a4101597fb6dda41010b3b729da4101587b6e9da41012b3fb65da41012a909bb725da41012a14efb6e5da410129bb2e5da41013c3fb21da41013b8ffbb721da41013b14cfb6e1da41013abb2e1da41013a3faa1da410139bb6a1da4101393b2a1da410138b2ea1da41013812f7fa61da41012f92efb661da41012f12e7b261da41012e92df7261da41012e12d7ae61da41012d92cf6e61da41012d12c72e61da41012c92bfea61da41012c12b7aa61da41012b92af6a61da41012b12a72a61da41012a929eea61da41013bfb6ea564100edbfb719641013affb6d964100ecbb72996410139fb6e9964100ebbb72596410138fb6e5964100eabb7219641012ffb6e1964100e9bb71d9641 0x1017b372ba56c101c876eba56c101bff6e3a56c101bf76dfa56c101bef6dba56c101aca1dba56c10178372b996c101bd76eb996c101bcf6e7996c101bc76e3996c101bbf6df996c101bb76fb2968101baf6fb2568101ba76faa568101b9f6faa168101b976fa6168101b8f6fa5d68101b876fa99681019e21db716c101af9db72d681019d21db256c1019ca1dae56c1019b661ed96c1019ba1daa56c1019a661e996c1019a999e1da616c101abf6fb2528101ab76faa528101aaf6faa128101aa76fa6128101a9f6fa9d28101a976fa5d28101a8f6fa1d28101a876fa99281019ff6fa19281018ce61f292c1018c661ed92c1018be61e992c1018b661e952c1018ba1da952c1018b18a61da552c1019c76eb98ec1019bf6e398ec1014db71f98ec1019af6df98ec100b86eb1d8e81017f661ed8ec1017ee61e98ec1017e61d258ec1017de1d254ec1016aa19254ec1017ce61ed8ac1017c661e98ac1018c66290ca81018be1690ca81017ae1d254ac1017a61e550a810179e1e58ca81017961e54ca810189578e1e50ca810188dd650ca8100a8551d8ca810188a98f706c101882d8f286c1017fa58f286c1017f298f246c1017ead8f146c1012f98cb146c1012f20cad86c1017d298ed46c1017ca18ea46c1012d618aa46c1012d18caa46c1012c94caa46c10169661e986c1012ba0ca986c1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x42b4ef568fa990c641074310804047c21bbd780c33677737e1700620fda87807b6a196410ba8628042ea18e012704fa4240b7632806ddb256c101da91d56b5b883f6e8e010fdba78043f6ea601000006f05db0025d94c1376cba7659043f7262010a7632804cc53beeb258e81bac863a049a4cccfdc3f721e0113801fc7b6ff2ac101fbfb6ff26c101fb7b6fea6c101faf6ebb26c101fa76fb2a68101f9fb6fe62c101abb72ba62c101f8f6eba62c101f876fb2628101eff6fb21e8101ef76faa1e8101ef1dc66372de8101dbe63729e8101db6636e9e8101c8b65ff9ac101db361ff9ac101da9d9e61ff9ac101ebfb6ff1ac101eb7b6fe9ac101be3a5fe9ac101ea76ebb1ac101bd365fb1ac101bcae5fb1ac101cf361fb1ac1019ab727a9ac101dff6e7a9ac10199b723a9ac101def6e3a9ac101de76dfa9ac101b9365fa9ac101b8b25fa9ac101cb361fa9ac101cab21fa9ac101ca1c9661fa9ac101db76fb29a8101c91c8661f71ac101c89bfe61f6dac101c81bf661f69ac101d9aa372da8101d91aba6372da8101d8a9f72da8101d81ab25f72da8101cf9bda1f72da8101bd21f729a8101bca1f6e9a8101a8a636e5a8101a8ae5f29ac101bb2e1f29ac101ba9b9e61f29ac101ba1b9661ee9ac101b99b8e61e9dac101cafb6fd96c101ca76dbb16c1017c3723a96c101c976e3a96c1 (cond (Nat.blt j 8) 0x1542761b05d9404366f87eb5a80096435041f819cee403faa5014383c1d41cc3f6e0e0157d13f133344b43fa6160100b8654056fed3258e81b5c964a042e14ca0106085bca17258e8173ba9854390432150a01a6542190400724296eb6def95ec181da18d4ea4a36963963f00fd98405c0c5c85c019c2b41e95c9dfc3fa9960112112f5b5063064065433005d0cf9ec54a13991b108a61298ac10682277396b56e1b8ca74a041ace3c062f3a376400fecb6043fae62017703777600fdb98804d80c0fdc9780403f725010a30fd980805148fd459cb3a516b2f723f0650feca98041993d90a803b29941333461984ca2b047e14fa6329d28172d6b5974c63b05d0a986c10b9742804062562b06c000007f0400000fc171ea0fccdecde4036a60416b47003f6a50100fda840401950dc10fd9838043f6612010fd9828054983f60ca014d4f402594d412c036e0c8100b832405cfdba260a986c142d194cd4c43f6996010e00ee574b7c965a043f61d6010b7532804fbc03e26a4146672b8ca64a0407755323e06a276b2feb8c963a042e54a661298ec100a64350402e10d011beb8c974a059de5d298ec101be17dc000017c13600fdca98047e4f96d97292c10fdb65805d90ed59dd29536fa5e50b86328066298ca8147346d0fbb8fda6a0403f699010fda648043f6e1e010fb8748043f58ca01 0x43ac18680c480bcc3c4abc1ac381cfd7ecfeed325ce810018e0061c18b429dbf5c9dfe98a58940298c8c100a65310488d7ac4f803a94d411b2b5c963a042a213258e810a80fdb5380418a807777926f26b7e32290aa0ac0ab018a018b93402195141fea86590402a194c10fa4630bf0be4f343d339277b7ca63a045b83f6dce01016d84b1af9b91be9fb4e0bc0bb061ec01d949414a14794391651630ff2734690ba8748043faa1e0100ca872044cd1908062bd7f80194c80100864350448ed3218e81b7c864a06a1ba56c177573de95320904af805750ff0f0b7ca86a055b805a97e06ad4210a23e16b1060b10943faa520174d0b9732804863353f07a973a60b04ad25298ca8100b9844042e610a01428730a042e508201015a03951e1ce8385aa1edc78040ea1786780c02995141683b0e015f83298ca015650e27b46a51bd0e71756750076320042e1cca015230f17b852d4737356b500ca652048e83f7196010b87528042e1d5201523527310a04b82d718ca810db52080444a4b5da64a04150c42010bf0002dd50410b5420805bfd09cc42814760b874280403e80fea9580504b90ac7a266f3e30643a36736a56af6c198ef4e84eb5c984a04032610810fe984805c903f72120116bea6543904e916a08980321d4810c87548049ca55298ec100c975606d321ce810c9542804182b)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x10668018291f300dca950772bfa6c12ff5734802ea1d010ad0ba754805dcc192600a7651053a93a0e064edaa8ef86c592e98e8117954ca63a05ea85d03fb152017e321cfe9521904db212a54e81377060a42ea10a0106198c9944281842951b07fa544241018d018f900ec9510429c7a436dd8a011869cd2c05fb2ef00ba87205d914b9fd801d94d41065b018f41a30ba63280402dd94c176ba85a04ef2152a4ec1853a91b056805fee1b256c10fecb78045b4e902ea192011b2dba56c1cb8e95b05dcddae1528164b853a05ef40fe9543907fa54c6413203347ba017a41838060d9cb5c9dc8c3d91dc3dc186646d0f500fdca40441c5c831240638d3aaddb296c14b11ab5711620743a9017f01833724720474090f02842881f4ca96d000f44331650fdb848052f88e802e610810ff0ec0018f50636fc470732060bd0e0d4ac1f053c062f403fa99415a7fea64390419200fc62e2f0137061ec03990d4100b874407fa99524143700e654505de8ac89d04b42e1d4e010fd3bf0ec0bc463985a63b0429c2e6152017ab0fdb5480615298ec1279018e018e97576f046473019dd055344b81f00f257c061c4186f1272fa43006a0f80720e76224222418b77b47667f2327610a04acffa984241842a61b04063406395900b864405dbd213d6f572b7fe17713a3018ac0b86548042e194e01 0x106384af6a6148641065ec19791aa0f716b1ad0b8520806a5d482411ac3700dc854804a9f73fa62810092e153f7e367732153d62b6a5065a86a802150d41065f402e614810db985804da0021d4c817f72634a766f0db532804be8be050db875804aa4abc7f152e18e81720060983e00065887d94531535665282dc6c8566b54bddb6711037261601854963b0406b2064fc7cd166252e1c2d373faa681454c46b999cbcd766d6f31365337b766b2f57bd2ef12b49316c3715155b91671767a9064d0f0fe954806a550c6410043102055258ca810660600610630650670681b0160007b4d6ee3859cdb0f416d14b9ec9998bc003ae988163b00feba504689e89ed81937254a8192d00feca5069bb28e8123200ca6310436e596016306642740db97480436e5d60150f69361101a8c19301e4a9654390437259601006543505b880194c8c113a33f08753280401d50c415a51227754ff7a36372e17a94fd064805e98ccafcaeee72996810fec98804372612010f4636849632a0418a528f8f995086410b9754806a5d4c641c97e65b05094c42810dc97480421d08201749632a0400b954280421508201087542807a550c241a97543904010c40010dc97580421d04201ec9741907b25cc6411690f9019958bc18770629818a806716a064a02c575bf56353100cba93055f95913a001948481) (cond (Nat.blt j 12) 0x438419650619419bc27a0ad2280db954804fe02f41b82ec18320e70e30e501c8419e42780b6302dc19bc5b9060f56841ecd3828dbc4dec18633c01950cc15b66a46fe069941a67069b527a06f46f24a67b270aa89ec2c4cc0cb8f2e06ba6b66ec3780bcfeca31907fb284241964ca3b04029840c17948836e1c20187b964a0418018e40b30c187c061c1b642fc391509842c100eb75ca3b04e30f4770e001bd819b15ae060c95d81c02ea1520100a9857041d9b90db81836066dc02a58dc126a0a80aa5a9677066b01a3a065d0bec194036ea5012fcb9c965a05a95a9c02e59481061a157018ba4c1a3d068ec02594d81009763004182276e6a86a67a073a2780a72fe0db73280480618c36dd5201b74ca3b051ac36dd0a010b31b3427610a06dcf246c1009610305ee406e607632080402e5d401b75c93b05d52e8ec10a3061902b029429dd2d8ca8174b932a051924ca842c17af008d41d419a1073060603064fcba0b995d9fe9ab8ce0498e54b963a05ccc1863204d40064f4b98b91bc08cceca1ee596815f57770609489ee32596812240db8548042e150a01060e8b986f5d2e18a81063ec0064dcb80af98e8021d5181061fdd2e58e81060d87f834b80fa0db75380419a02e3001923064ccaf02e58ca0100edc95054d15980372a5012b72e92265e1065a0e00b532404036dd501 0x45d82fc74a01650eca65806df29968128b0db9538042986d81a723bd060e6a5508641954a10b056fc4f819e70a828b30d3a138f001a3d3f81371700699cbec4e44d41984d8032e59c1cb65439044e4183e2a70679819e46ec749532a0436e1d2013f60700722c4e4361d52010875408041a693b43ec654a10b05cc4186d481f16dee4b286c184db92a043fb61201ed7fa6b04dd43b5d520175db63a040068e4bb44ac49f2e7e9ac1000002f05ab835d4ca0100d7654048180361d0810fed748075fb25681d7eca6a041c0306406d00194eeee5728ec172000d9fb7f2e28187db65a043b61d2010019c3843a57fc18a37373e1062a4af83f9d94b883fc2dcdd4dc47065125066a464e7c654219049ac18c36e99601b97c65b04ee0365d520172d3752fb2807785fa061f9cc8ef0391d80af4dc0036e60010614b90db8728042c0da818a2cb9ea6b043618ca011f906884ad43cc1a43d02e019f706a9449c36150a01202a449c0361d501064984a0eb03bcec32e5d0e41725061acbcc3fb6620136c0d9732804365d0a01cb97319048800065a0ab50b329950e41a65431907e9950e413a73a90db9728043fb2e201729431a07b27e9ac1183b61ca01d8eca6a0763b256813a55328ec11461c037887db95a05af72e550e41b94ca3b04025508810db94280400b60ea0b75bc06181bd0df836e61201)))) (cond (Nat.blt j 20) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x100cba910418a5061fd6e418a100a863204032a194100ca96505db8196e00a963204372a1e015fc4f2cba951904006d8cdcc1abf06ad5ad1ac9ab9cb86c419387ec476064f85f85d849c6c81abb07a4281740fc0b6061c01878061c89c51d11c0190594794380be81b7b00d8654041aea429632a30b050a981ab1ad0bc0a61e61e44c6d8a0e557657087b542a043c03c83060f55d8ecb5a04d3f418e4000ebb9eca6a050c8b00eb95204b3403b65581edfcb5a07b7f2a68138183400193b00db872042c4032e15c15650e830f2ffb28c241060c03890aae7f29a810fed87805536d8e81edfb95a043b550a010327b29a810b9060ac3fb2d6010b6b54ca3b050ec50a600db954054e82f4006bf85e41a623a33ed0609c02e595011261aa0db542807b6550e410b613400dc956051f5d6e58e810dc5428042bc5d848ccf76ffaa681dbfec5a05fef153a8ec1010c41a7c33016e16f069e0f941a74671063d58e43943985c19a5cf5edc1a7206638dd4f8c64af0ff6f3061d4af8c9419fd00b7654041ae77223e81250dc87480580fdb74804fb8dfb6ffb22810a7010b0480197e121064d853ea07958361d4e0117f5b71a10d8532804f9a16e58e813790f9001a355c36e18e0100db842041a7d84b963a04ef41ab8067bca94ac838860018ee420069bcc8c5841a6500db984044f0036e5d0113d06c (cond (Nat.blt j 15) 0x4f881c019f567d0ab57b06f00a76320402e9d94100ba8700419ba0087630041bf20a07ab067942841b41b81bf042d2ab06fd8c949dc36ea1a012ad3252b27f24602af06dfe14aa46c12c306fe10957ac5ec95319050ac0062956069bd15b5527e954319040061f419e1067fcee1e9419bf07b2a506fc1d2ea0e8174b853a05494ac09c403fb254107d0feca6807b2a0c64100187707c3b33b24357e76b7067841d1085d9418c9fc1bea3f7dbafe9b04aad3fb5dba56c100ec95304495db72568120182b48776dca5a0695324ec10ba542805dae95281068fc18753f34589e94f246c14c196050c00186d0723a906a3f773b00db7420431d8ca0106ec9ffd3c443ef061c550ea46c1068e9db295281001868007643704021d0c41209b84ca3b057f4918a064dc021508012950a442c1015e2e3255281068c436e10a0106198f91d2e94e8174db83a057dae0f246c1648532a04192e07642080610a442c10018355eb45ea40060e019a654dcdd80197a58032a59c10c963280435d8ca0106cc02a18ca013af0f7cba86590536fd1149ddb6a56815f8239540372a5c17bd065ec8fc006df4dac197ecba931905cdc1971350cba9509052cba954907b2ea56416e600a9537058ed5851ec36e992010dba8780419f900a96420590e546c13ab874a53b0429c2fdc803e83dbfb2a564100cfdcb01966 0x10604a4281841a6600dba700418ef703da99324ec1062d82b01fc18eebb262814b7d7eba6a041906b4195d36a0e810018fa0ff436060881a3c322071b41d4500cba63041b72068fc1a390dca648069dae56c17f51f05c3e98b43dc1ae7499840063d81be90fb4320f34317fe068e03d03803841c630ac7e20715150e22320617ec00a9732041bf42fd071a1fddfec1a630be071901a2b6eb0f95e90bd06f4bb483b100098645048071b41c6b6be478062998f802a10dc12d300ba913072ea4424148183d832910b0585d92a0ca81602d41c02d81f402a10881062981941880063b41a03c90a5d98543190418f206af1889daa15281c95431905c0018e90ee425068dd0902c9afc3b56f4190195fac18d2bc36e9d20100a8742042bc2f802a190810fdba68041c34cba8319041841a2e0e17ec068983882b82bc1c3107a7b000ca7650403729c010ae1fe2ea070d5fa0f62acb9531905db6e568129db6e1681cb8531905143254c82417bf254c6410085322051d436a0ca010feda78076bb262810018b700a763004029d0c4106f0076430042e4fc0af01c270b10a07b647a76dba5a072e94c6417b27b835daa6168106fe11cd1e76ffa628144b96ea3256c175b64a853a04186613f0658ae9324ec174dba3a059294ca810dba42806e8f246c106f065ed0aa442810018bd06bbc18a70ac3e3)) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x48bb5dbb16c1002881aab1a04b7061f41c7656107908196b1691720b6001c6f065e819b0177435061e101666662b6062881abc061b8e881ced062814ac1c750f506c881ae806b80189ca8290193e5c2e8f4fe6e20b400a8744042a1d020141131db9db05953cd186a1b6d6c1a86dc5b0418600a84208041a73065dc7d8ca544281749510a05ea6e1f14ec132463a870a041af100db967043658c20184b932a041cbb064a003018fb38bfcd3330b6065847200065b019a22509c2a1cca010e61c1b33065bc01d0c4c10a874280436a1d20173c1c18f624be8832e0b1064f03b69d201a7db96a04006594032e544106bb0c064a01aaa06cc82fdf2c03b2e4411c1bae0ab064ac5ecb951907fb2546410fecba804073513912c60036a1941064c956b603fae59641feb951905413500193a0b506ca01ae200ba6310418fd501aa7ba6431905ba01a7e3018e01c3b69c2010eda6480402a1c0816b7a6db53a05da01a22b53c10b040edfcbaa041ebf2e54641fcb51090436a1c20176400036a1c0106be81d05841d436a192010da87280419266a21ed063fb63b25a81a7b964a072590c641015ba9f6d9281cb643190400648ca12843f1200ef5ef07e101c7a06bcf2d50c6415a9dad52c10699c00648018224e6068c03f52a9fb83b0182806988ca01c73060981ec1c753a766a06499c801c6f 0x1001ce1068881c34067b149c18a66e046f073a4fcc1b365aa0739c1a6e57546a06ee11ccfd01d3f46e3e057d0095215040254c5417e873e4e4070b8facfa4fa01ba843a538b8c964a0418b3062a7fb2596415681eb064eca8659040072ec1b26069a15bc1cb75785215770601be0ff6ba1ea7e44e074a963a0540874318040072e019e34fe57406c8dd3eb074d818b9065cd5dc0298c8813eb00a6324042a58ca01515c818a21b80f90dba32805acc02a5d08174a632a046c0785fb4a0a43108055821d298ec10d8742804dfda9019bcba4c53b044c00299080142a310a0509944281ba3c51b041ab1006b9d0e546c187a964a041b7c00400a6544054881d270738c1ba03b96e6ba6c95b0439800728c19ae1291b34ea4e953f00a7653046a94dc5e42d01977065e40329954106af1cd1206bb0197c186b81cf9143241d2306df32950c6416e16bf13d12e1a36330019aa3b2073f53941b761a10ba640805bcd59deec4a81a7b1370019a8071f538d4e41ae8cba9659046a41cf4065dc1ab7065cc1971065d46905cc1ca206dd4edc417e063dc186156573967b76d5221aa3ae061c6a1b256c1526066dbfecaa040066901ae44bf1763ac073df2990c641a64c53b04295498193a130090945e9ba958048c006684ea41cf40668d9ac187d874a93b043fb2a20123822ffec531907b7f2a281) (cond (Nat.blt j 19) 0x1134729310a0439ee4f146c106cdc006e80b071810e81b7c133383ec19203c5d01bb600ba9410483c3b6a5e0100da9440449c1be926ca43c51b0761bb16c13c0064f002a1d18106fec1bf3068dc52b4471064b41bb3001daf06de01b74a7b984a044aae9d0c64116a843951b04032e58c1ecb965907f2e59641063c81c3287db94a041beb06f9c3b2a36e528132642a0630eda878043e76a7b16c123dfec51090763b25281942c51b040073e54fc18fa064e16d41dc1b6407e07406fc01881aa65ad073d56d88087f04f5be019c8a01c400688c1cfe06a9402194dc10ba8538056a81bed4a8429194f0192906d8c7fc1925066c41abf065c418bb5bf59bd50a12901b6b06894b0709c1f10bd084890727346c471851a90b04fc8eb8fd81bbe47d422843a91b05aa5bf50ee1468106eb80067f41a33073e01be96c1a7f5a647b4250065322054dc192406cf87e81920066b01ae85c1aba065b018b65ba062f9ec1bc0fd908d1fc1b6644607742a1ff0eca878051982e1882013ec062e8ea0fc001948001151d9db4d8d797fa54824106de8ff59f90c8006a9fb254424173e3f606ff00068ac1c39530063f41b371f3066941cf00dca638043b298e013e53a1ecafe9b042c91bd0816f8fdcca4ff1d2e98e8106fdd5d4fc41d733f3861a90b059f90ae1868100db644041b7c06dfad3298e81 0x13801f831d071e1fd84e45a018e813e281bac073b882c0065b5e84db63a04d9df060892bc1cf2001da206b8c1cf5076a0d065dea1ad96c1062a94b928038819aa066d01bee066818f402a5510100a9524049071901cb4201e01c72071a9fc058858ccad8c581356ee066901ba606bf81c2ab92c51b04bf612e5ce81065b818a443a13e742951b041ce5a4db92a043fb692010658d487db63a04cf40075e01ab9073ac1aa30a951080419a0066919a01cf92a5071b81d7d27000ba86304196b652a429aa1b2d6c106ca81be6a86c65b053f4187d579077c82d94851cc2d419a706f858c01bc5e1d2a54a8174a953a041c01c41c81ce162113e47e0b626e5314ec1dc5310907f14c4241ec5310905d8c492a1bb16c1070353f05a0eea6fc5b04ab01c33d8ea64a040064ec6bc98c1acdc69f6e52811c1820070197ec036a18c106a1bb070cc192ffed86590613718e810ed8428040067104fc52a4070ac1a8023c06da81a03e6e5bb16c10650da8428044f2a12d4ec12a00709f63ae5281001d3e06ebc1867563076f8183b065c41bab064f5690193f067e41b355fa075910c5942c155816164689a71d064b81c6e070a01c2412933746800ca845040361910119c74036e510131d06fd50ea5468113406fd89e76bb2d2813ed0f146c1700076fb2e508641cb94319041d687bb0db9328042a1c8201))) (cond (Nat.blt j 23) (cond (Nat.blt j 21) 0x1063bd68002a19101072e07b818f65f20fd067d81a20070e819ec57a4ec12e6a9077cc18f036e3f64aa0db9648043a5a0eb0ec181b6b286bcde01c419f1074d4c3e7077e8507c0c18c1a03b618a013ad01efe93714e813ad0703ab001af3077a1a9002e594c14fa0799419fa06bd05d41b787bc772b96fc5b04eaa936d8e81edfb98a041ac006c901d3606bb819f63ec0e04f6079844941c301c85704e2124067d01862060d81d32193bc029d91012ae108db6bb2e28100ec95504606dcc006ba81b20074c819f23e856c4be120060f81d2e4eb0bc4f2078f4484183266e0a74318041c2b00dcb910437254e015f6062f41de2101b2e1314ec10bc07322e37d603b618e01001ae44ec078dc19ea06a06ba76dc5b0403f25541db6fc5b048a54edfc98a041c40076d01af50749c1abf072ac18bd5b94e70e4078c83d95852cc3d419bd06785a941d362e20679c1c21066cd9c01dba5fa2ad7d4061060066a41b690774c90b200cb965042c82cc19a406cc85fcef0eb43dcca94b53b04600da874059886bc5d418f2062b0183006090369d0601073fd8fd2f019c1f018036a50a01061da9fc5b04063f06616306ae84001db25c19a12a506ff6a2e592811af071d81c7e32a7fc070d8cdc19b0001bf73b30db973804e8d19818b016a0c2ad90803a4060bc1ce50002a61041071c41c6b582065bc3 (cond (Nat.blt j 22) 0x1074c54f41ea86dc061ac1d255bc1321a86a7077781cf56e66819fb3a9072d41a2f65bf41a271819f94f9078c01df4067f45b8192d0a8620807b2588241068c41a356f91eb37d0ad068ac1d7137fa4b962a043f6e9201001b66075e01e2506cc01a32069901d2c12d6f60649868d4e01ea3597061981d206a207200a8634041df65c1ce9063f4192d6e05019f51c4009843704192800a8322045bc1e285af5211635b4581ced3a1072b41a274419f7627068ac19255a66e2072a41c73248981d6b073d54b818733879429c0078841a60074a04a41a2a068b9bc81a326bd078a53a76ba61281265067bc1cbd264a4b963a041ca66bc6bf063b85b00077f81b2906cfc1d71068bd6ad3f44fc1927063fc1a3d074954c41e7c3d0060fc1cf95b012617c67b06b481ce96ba3819ef37d072a41a2335bc419fb0789019f3068a5bad88c1a27068adbbc18f7064849c4294036e9c8100dba420488292e18e81a4b862a041ced074941d63061add2e18e811bc072981f93a019e8b7c963a055f045240608c1cb3622072c50ae5468142b761a044cc1beb067bc192f43556d001a22068d01cfc0fd6e66ac0dc84280402e10881477072b019ee5fd060881cae00af8df81dfa061c53f81d61001df106cc81d6406bf01a30073e05bd4901e6f00543170402550541060c01cea66c0f7701de100a9646041cb3 0x10feda880403b6a5010eda8280403b6a101066cd18928deedefc1c7906cfc36d8ca016ea768070b81d7e0ed9828041c73731b60b060a9cc68173dba7c63b0406a507891be41ca5067a4036ea081067901dbb001e3c06df41daf06d9c193d07989be01c335e956f069ec1a6f53b07ae81d63072a45f41b45901a3b06e06994187d074dce6f1334571102a81b3b068b418bf0096322050d44a88f44a5ca5442811f00718418ef12b0ae12a0fe001b6406de81a78075805841a622d7fc7e81938078fc193a6bf068b81a6672a076ecd9ccc46fc53321b7112815b01eb717b069b01ca64b407ac460c18ac1ec1fc1fd3e562d1ef7a8201a3e1f006bf81ce41f784b632a047c018ed070fc006d881a6a072901a76074f84fc1a601b5243698ca01064dccb81e3c32fa86b95b041a62726076dcd8c6ed2c02072995a01eb3066067061d81d30074a1b908e4ce80065bc1c71ecb9509041c281ffa8db96a07fb254241134daec96a040078bc1b70076881b3a064c01a6e074d95881ead060061061c01d2a5e11ad6ac068f04ddc805c56f14b85c01a606eb078d4192813f064e01f018c1cfa7c1a203ae072e81a34781a2472248f12c2c1df9173c96e95b041a211418ad062841d7d07153aa7b864a05a6e62a93a400fe9550721394ec106ee80078a81b3506dac1d7d068ed6dd4a45ac1933064ac1a69)) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x7617992c1382614c601077fc1db398ba75a05d5298ec1b84c63b0662dd5281098431804025fe76dff9ac125ccca2c3f6e0a017ef2cc340074981e2e0fed858042a82a4036e08817ea82b731a0428add318ec1241938073f003fb19417f1dcafe6b05cac3e6082010f9842805f9a0add028198ba74a07b29d024102176dd28198db75a054941a41970004c8032e9941074c01868001c2372907aa1df41d29069b436ea16010dba8480436ea0a0107985d841af8076e9ca9689a941f6c061981cb207a8c1f656d8ca8100dba66041e2006fd81bb0eda654907b6990e4100a632004192997a632a05d821298ca8185a632a0418b8063c8890361cca014b0077c436e60a01078895e41daacba3109065d6d8ec1069b14c5d82c1431760b060a94c68182a431a05a00cba7307b2e9da410610630da732804029cc581feca76907fb69da41da7ec6b041cbbfec610906e9718ec1ba4c63b0436e952010dba52804c9550a9c6c1a52c61b069318ca811a176e9281d8eca5a0426150a0156637296814c046a00d8522057bc3fb54a010d543180757b292810036e9d60100dba7405dc5d698ca8148a6e10d975280436dd4a0106798977077e071f81ca4cbae63b06dd718ec1d8ecb7a040ecba73904e0fecb98041b3806cd81c7c7b477c77000d9822043fb60a01001ba962e2dc8c1caf6af0689c1de6 0x418f67f506eb01e6e7be06392d9718ec1065bc18ef07d9818bf073dc19e1062f41f3a062ec03b71841061a803190d4106cc41d63069a41950f046340bf1220c1ec1ce9066e42841e2707806ab85c64b041e41d01e72078075076002a42a96b83c9dc4007ecc1d30068e150a986c1064acc06b076004c1ec818f206af8186407d06be83b65460107c801f22074f42e84b4036a158100d875004036e94c100d975304709753180401d50dc1531a60b06635d528184ba53a041e2e00495e9c1f267fb0769c1aeb068e41a6f0f24ba0d6cd4bc3f61520165d881860077d95fc1cb8070066a0007ac801cc8541548732a045481e7f00954240656dd0a8195ba74a05df000ba852804e3dab11060e02550c601077b41caf95db74a04198197e001c7577b7ef075ec18b9071c419ad06db41e2f00b643504196c078a01c2e7b577e00b653504192f065fc18b906bcdbe17d652d8ca8107498b632a043a41ed7d01e7b079cc1e6b06f06a8c1cff069f4183b0ba732805cc6982c107584029d4c41428731a054a1cc6810a60db8528058181823302f1c0fd85280528c036614c1060a6e1718ec1074d01dbe601970567569066c89d82ae16e9d2810036610a010d985280662e95281985b64b04754a632a041e235f51c03eb074c81cf206e078e81bc1b38077e81ae07f80b1459281d2c66c065a361798ec1) (cond (Nat.blt j 26) 0x1061c01dfc063f81ca27fc062c9717798a732a040062b01b6207cf5e063f81cea068a81ef0063f02860076c97178061b81dfa064e01802b00261458107fe9fe41beb07ab419234419eb07a9c3901b6b078ec18347fd061066bc18ff074dc1a21481f6a064e41aab06c941da106bfc02e9d181581e70101a7a0a448f0a607bb00261090198b742a0439dfc8007db81b2f00db856041b66078da52e9ce8100a7437041fbd0730e307bd81eac079e152e9ce8184ba73a053d01e34475542871b05ead0a1d46815fa6aab85c61b05d46982c10d8510804007bdc1b3207cb4e064a01af0201d72061f018ee072e819fa07b8018ec0a0c01da21c5a0183e077a907ea06ef01e7e063d2d9318ec1066ec1e7706cec1e2b07d881b2306091fb51065fc18ef0749c19f10db9518041f39065081d9746d001ef107bac19462018819e9062841dad001eba06cb81f29281b38063a81f377e607d94183a077981b2a0e1061f05804cc007be81ef2062061dc1b2d07ca09063a41cb5067d41ebb0639c282b075f6dcb186c106cd81de2078997e4b0648019221627e4064901af006ba83fb65201181ee794b732a0652e9ca8194db72a0419e2a72c61b041da5061cc2b0007bcc4f1ef818fe06ba81b2607c84036e608107cd81af700db852041830076f018fa0a08b2e98424107abc1b2d076e57c003726081 0x1064e01c3a4019ea072f01c787bd084310806152d8ec10619c2610820109afc5b83c43c006b77ec753a61b05bac007d8c1b7607dc41c8196c06cd01b01c6806fd8182e065b81b3a06e801e2c079c01932073f81a3e07c9198c1d4196a072d81a34064c01ff906e701ab006d0c1bc1cae068c021cc4201077cc28730fa0779418e106f001930072d01b7407dbc1c01a32065a81c6606df81e6e06fd0182c065b01b3807fdda06ab821cc8201061fc1e2b072fcd7a1062f4192d072c41bfb07afc1c31067f41eb90f6073ec1a3b07c841cf906853a0778f6ebf9ac132a610a041d3b94ba32a041a24001f34062e41b6f07da81ac192b073dc1a3707bf419290a1b41dbf06406de41e69072bc1a2d065941f780a4301b2d08194184007cec18b8064a0286c076f81f7506fb81826061841bf607ae8192a070b002d9514106db41f68069066ec1dc1e4193b07ec98e81b01961072b41b770799c1e3b0788c1f7e06cfc2ac1cab28c009751206dd7186c195b731a04196006ca03fb65601065841b2d061d41e21067076ac19f307abc4a83b01cb50689c1fa006d941825071941f720af4a606e534081ef507d5a907c7bd062ed7e81d330688c006fa0187406da01f6306406dc81e6200ba9420650a986c1062c01920072901bee07ac819220709019f007ab03a402610981203b9fe4007ca41e41be4))))) (cond (Nat.blt j 40) (cond (Nat.blt j 33) (cond (Nat.blt j 30) (cond (Nat.blt j 28) 0x41968071a81a3607bc84bc1bb6079881e7a07a981fbd06df99e42ac19a0065e81ff1073b01dee16d0ea10907ba84d6636dd28100a7435041a640ee061701f800658c28a7077e5407d9418f30739c1c3107bd419650719c1ba907e902941a3307bbc4b01c290618419a106db41a81eb9065fc1c7b06afc1b67077a41bb3079dc1fba06dec187c7419f7073a41a67072953995e01d03bd6b03b41b6176e12810fc0085422050a14c6817fa005310305be41c80077981c2c07bc01960071881ba407dfc2801a2e07ba8594197a071d81c24060f0197c06da0f07d81d07cc01de4063b8193e0738849c18776019f2061801ca00a906d0fd6b90e807ab069d61260a8068f8006e8c1f7e07f07ed01b754e00708c183b07ee818af078ec1b7f6fe381f3f065e41c75061d81c2b07bbc193f071857067c4183f081ee11c60a86b8001ba207df41f81978071d01c22060e8197a06d981c2a07bb8193e071801a2c07ba261358ec112a1c3001ba007dec1f01976071c81c20060e0197806d901c2807bb0193c070f81a2a07b9818735019ee060f01d6a077f9ad1ad4307af86129743a61b04006df81f7907a07ebc1b704bb06ff8183607ed418aa078d81b7a6f9065d01c70064e01cbc843a61b043d82079b401c1f3806df01f77078065c81c6e06ff01834065d01b60062a01e34073a0186f070901ee8 (cond (Nat.blt j 29) 0x10a0a01be707f8838c19bd072e4f06e941fc1ff806ee5ad03981ff4062e81c6f07ccc19a3072941ec1a3506fc418a30a0803a01d2706eec7b81bb516b0768403b20d01076c019c0320c8c16f91ff55bea576e128140d38f5c1e34001b81f7f0718c187b0a0901be307ef82fc19b9072d4b0788c19bb06e9c1bed07ac41ebd07fd01bb5062d81c6b07cbc197f072841dc1a3107fe818ef079ec1bbf07ff0197d072fc8601842b9eb50241ebf07cd471260a998ba73a041f6009431080557a9543761b0550e186c1078bdccda8d20ac0ab3cca144281001c3d061d41ff4063a41e7506ee41bbd07ee02e419b3072bc1a01f79065e41ff600ed63305169e98907ae01be607aaa56ea12810718c1f27062b8187700e65350419ea07fec02a184c107fa81bab071dc1b41a27073e41a77065cc806bc491dbb850954208050a0c4281428610a049078980070d4186d07fb018e1079b41bb106ed41fb00b1066ac1ca706007dc5dfc02ea108107ac01aea066b01b7807f941ba6065b81cf2072c01f818286787280ff78f001bb307eb82bc1fe406e94196f073cc1a7100a8730041aea0db8328041aeb7c1c3907bf41c31061a418a4061b4196b532610b041aec0788262e94e81b83c61b04260c4201001f7906eb01fa70a8066881c7e070b01864066901b705c1f68065077b018f6065981cea070d01ef8 0x1064e81ee612c437610a0419e7075ac190197b260063942864070a46f86ff2e990e41073a2616992c1854a73b0402a1504107eb41f7bba5c64b05fc2576e92811f685a732a047cc2614820152a430a0400728c192f07aec18bb063d81cab07dbc19bd072fc66819711c1d61236066fc1ce10708c1ffe0ff06ab41f69cba743904283906ff86cc6d019f8075b81cfe0a2a4b1c1ba2207b87c0900a75400430ff7e9547610a041fa43df980073ec1c7f064ac1eb7062dc18f20729c1f6b066e41cbb00c6545055065b2e9f196c10a0d01bf91af0a292129d4e8106df01d3a84a532a0479e636e968109853280479c196322c84a732a041dbe067c3f2e9da411a806fdc1ff20f3070841ee500ba9520419ec07690282706fa019e40a0ec19b27e007ee01fb2954a62b0615298ac10ed954805adc2615020113d54a610a041b790798c1e61ba2c61b06576e8a8194dba2a041fa20e4852b61b041bad62085db73a043b614a01001bea07f943981ffb06ef019e0071a818a20a08418f607a881be6072f01d41fa62027b45c1ee67a30c1e41e68001fb61c1be907f9039419bf072ec1c690628419e106eb41d01fa50a2064cc19a30749c1c7107cd419a50729c1a7307cbc5b01bf3079fc1ffa06eedad83a019bd066dc282e06fec28220ea06a0781655b0001fb5066881d261803b18c010719c187f)) (cond (Nat.blt j 31) 0x419200a1fc1c641fa0600610dba518048d87e01da5066d49e9e07ee41c670a18858c1a3d71d341eb70688c1d2506bc41fad07aa41ffd009852204188029484411c1d9f00ba425048c428e525088894720007a0738c196f07bec1ceb07ebc19fd073fc18fb0a1e81c3f1f56dc2321f40768419b1276681fb50718c283e13f068e5864907acc19ff077ac1b2b07fc72e9c8641071b01f3006d074801aec07ea01ea400a732006569cca816cff81ff40ed952805bba3c61b05852a310a048a87f94a90c681005067d41d79072ec196707bcc1c819a926e063cc2872070dc7b07b41ce307e9c1c3b0a0d84dc1a31401cf7074dc34524c1fbf50182322a594a984281580072e418f1064b01ce107e9419f5073dc3b41c390a0d04d41aa71ddfc29370c1c0196507bc419f3075dc1d3507eb5df81e90a9842813f952b225001cb7063bc286e0658c1eef070cc1b87a8192a072fc1fa3067cc1cf50eb070dc283213306a941a2d067c41d75074cc4d4907eac77b2e950e411262950a8100a542205de81fe05270751f722101107fc41cb3064fc1eeb063ac1926072ec1f7f067b41cef581a819a15c1d2f0629dade629d52810ba003072c4193d07ba41c310a0b04b41a2712f3c18e906490026151012250b86b4001c2f067ac282a12b0689402e984c1073f03981cb607de81cec06ae01f74074a81cae (cond (Nat.blt j 32) 0x41f7500a95130419e6314f1cac00799c1e310a5b0307ddc1f6d0678418b3077841d392eb062ddb07dcc19e5b95c51b054e800a5c8a84282300cba4506e97186c127e00a851304808b9819680a39c1f01cac0a0f098c9cc00098517065690c68198a431a042a550a010658e55318ec142357800029509010a4fdc46606d90031d84c107fdd1d836e98e010e7b43c61b0550f186c1007542405fa429d50a010b7542806e9b152c1007532004021d44c107f9990dd46c111cb402dd0c4107f881fe006ca8cb0193446c076a0ac91a8031944011c027806ac01fae9f256c1e65431904031945c1076542804032544c12ab001d70073f01cf4068b81fe0064b019a0076c81d300659c28ab07cb01dc1c700ab2270dba8380419e1077241fe70c426006cfc02a10c4107ff81fb02350610b30076c1bc282f0a823f078177266001d6c073c0197c07ca019280658c1cf807ef01a2a074b01cc29c19be0740a29c1c6c2221c1fae07506fc01b83e158c60085426042825541ebf0a0b41dad07ac72e94864123a00a5320050a94c68142a22c3d0c80071ac28661670a1f01c3d0695a8068941da9073ac197707c8c28819b927e0648c1a630750a2881c671fc068e428b0066d41881fbd241e31101b3923898dba4a041901fa81221e3070a99f6136dce81376001fc1ce8065d01f20073c01fb4068881d24 0x1460001fb7068ac1da307ef4cd41b0b00b9513041fba075e01da0078a82975569078801e22472525a8db54a042a190a015244e3002a01ead079dc366152010a1a829b11740730a854280429a22670a2acb0a6f8907eec1fb507ec41a25063dc01d949c1061f01e24075f0cb81d72063e801d508010a7981fb552b0689c1d6757d078872e5486415b2cb9510905da9d800255080106fa81bb8072b81ba676c434067d02860432436510a05ca50c281001a829a80a54af0a185380abc25419a907c077c419be185dc1b63132060dc00a1812fc1c3a326066a01ec19bd145d81b62131060d8007c6c1a028a12c283f4be06a2bd609f8a070e4c9528419a7067ec1e82ea54a010a494292307cc81cfc0ba066edde402ea558100a654304036a54410739cbeca06cf49f803b6a581060c01832543760b044a80365d50182a430a045b41a652b407db49dc1eb5001cc28363c36950a012b324197d067c428fc073d402a615410b006fe9dbc1ce000da95604e2f32eb0d98208049fc9d7fb65464195d871a07b2e946412e882a610a041ce806980aa4b940079bc1e390a5d12b019740a4d018bb061841d3f43600cba95058f189818be0a6ad6a9200a86360419eb62333dec9541907f2550e4172e57c0679d5d819ef57e32e57d001e6a078d0296f07de81f700679018b6077901d3c2ee062e802994401))) (cond (Nat.blt j 36) (cond (Nat.blt j 34) 0x4021909410a1f4307db53a212e54e8106a919f4007bc41de307ff4dd41ac1bab0a09429b606ea418e9064acee0ef8283d0a1a41a66063801aa51c1ef50708c1f6707da41b6bc86e95b05d3218e8106584371d0a010a1a373fa1e8106f87a1be56c100dbc1db70a6c1bfc1d7d060b8193d062dc286506d941bbb001eea07fc01a64076f01ff636e076d81dba0a6bc1ffa1802a151010a1cc40a7a01f353401d9094106206e896f01ffc3e6cb843190428796723b407ad41a790a0fd2f01b7f6fb075e4182a064e418b30a1841b6106edc007ac01fec06980da81ff606990c5ba078f8007abc29bc07fac1a3f369076c41db50a6a029aa07fbc1ff552200ba8530402a1d441101e3b06df56dcdb81a610770a78875bf00a764604287407ac0b72d069d01b364b7062b81b7a060943721ca01001ee007f981a3a076c81fec36407fc0611aa7db95a056cc369d8a010029bc07f8c1a37078dc1fe70629d3c828ab533ba8431904007a941fe1068d41dad07f9c1d797740a4981fe50768ccfc1dab078d41feb0054213041a386705ae06dc18c9456377dcb54219055901bb95630a1cc1ea95492119430087426041bfa07a981e760a1a94f55d8077d07ef41a31076a41fe333b07f9d6ad107f841d7f0769c1e3100a8722055dd7a51dc3b69ca0152b3bd53a4ea07adee5b14ac1009642004006fe0f (cond (Nat.blt j 35) 0x5be93282a2c07de53f01981f331418f70a706f9d8850ac28bf081fa7522070fc1abf778001f2c077f828383b00a606f9828600a7bc1ff6077e029f106f9019243f30a1e01aa1063ec2070f9d80188186f0a29018f80c1ba2001f2b06f8c1dfd0a0dcebc2941be50a0fc29f00648cfc8287706a8018fa06afc29ee07fd41fa107e8c1ba506e85c42b751a05c0a288180197c07cb828a4741bfe79f001dfb0a0d429ee0a3ccfb81dbd090064841be30a0f400a3c828f8077e8283407798eb04881fa2a4b953a041c39079fd7896c15e96a9dc818a3749320a041dea07cd9096936e4e8146b079d5e981bb97a8001eee0ff0a0a81a7e077d82830063d82a610a0b81dec3a80a0d1584182a06a89ae8eb97e01bba2c1e7c07562e5bf5ad7e700db98605fad6b81c23062ae1254ca815ac0a2f01ee0cb53209041c353f55a600864220436e19201c96421904eb93818c0eb01e706b507b821b6d4e8177e0ed864804007b942821069d41ded0a09c1db9063b42a380a0941de337f077ac1e750a780282b538482a3e0a8f01e77068dc50748c7bc1a690c1a795ef00cb953058901c2c5fe57c57d5780029f00a7e13a018e352e0a83208055b82b11e118c1f6c001ee10a7b81ffd069c41de90a08cdec1de7063a429bc0a08428270715eb3a2069d4fd429d90a0100a8646041f614e400863210428a6 0x42ab00a1fc026150c167107dd818350aacc1873070b199828a60a2881aeacb85439072e190e410d6b19f0506c88007ce4292d5ac1380e306345006bb5c94fe45069d02a34065841e6d078fc1e3b3f35365ad06bac489c9c2aac5a9732eba62c15aa06b990c49f5c94036a19010a48c1f2f081aff6a006f67f072859dd9f19e01af1017d9adc19650728019bf06e07cb1e88007dac5981cb5067c029295a80a6b0372952013a6069c01ae40076546041aaa0a7b829ec071dc1aaf061882923069cc3b3d9508641063c41db23723e63be373063a81c28cbaf65b072eb996c1367076f818e924eefb7f2e681975a63b04c83b2bd96c13ba7eb1a0d9eca7a041b32a75c63b041eeb004ec28fe57d1290b450cf72e90864137b06ad41f7d241a6506a8029e40a7881ead070edf901da90688428f3360069f802a108412fa17b1b00dba738059819cc029d08c13777ef07de01f7606ca2ebf196817ecedfba7a041afe0ed742805d36d8e81001f370a8dae990864107cf01bc1fa2068ec29fb066881eb007898ee93f41dfe0076547043a1bb419a500cba850418036a18e012c1df70a2f418fd0ad0d5bc8063d828e500a7544040c954219041faa525fc9510905fe1e06b859881ab377a661071869f6e12810a380007bdc1f2d06a8c296e0a0f428370a0cc1aa7063fc1ea7077fc1dfd3b1077d42839)) (cond (Nat.blt j 38) (cond (Nat.blt j 37) 0x10a38428b90a2f418037258e01060e01c2007088186e064fc193e061f01863074aaa5d08641061f43fb5d6015f107ba0296e00d7644075fb25281060edeec18ab0628a50b286c10628c0102aed5f90a688d07ad01e3e0a5d828e200a643104800ba435041a693e6001fa31b42c1b3706237920297b00a854204a8002950d415cdcc02994c0100a65370419a706aec1b2f06bec18ac06bc01c750a2ec1ae2069cc19691eecba431904fbd737ad9fba5a04a9c28a33fe6000829781ab5797801ac000004f041eae07aa1b0a5a8ebc1aec3b91f436d006a980aab9606ad41b29681af00a2d418a83b03ae0065427041c01c42a7d00a5423040299084100a642304d9c19ea00a6525041ca406b941c6a0a4c0193e00d87440450a5ac7b4d9818f00ed985804036614810738c1dff3e2fcba439041881fe237406dd801a0301aff0a2ac187e06aac2a3207fbc36e58e013a007f8836ea560106fa402e950411bb00a5433041eb1068fcd9dd52d8ec13bb00db7500436550a013e907ee81fb800d975606e9ff1ac106da0182d06d83b7ee968177b77d002a77079e1d840299500106ad4007de02936286f818bd00ba8440420678c1c390c19e707fd40069f01af00a7ec287c07780007cfdcac1ae906bcc18ba5b213e0a8e82a380659c1e67079941e61070dcfe56cc1e2d0086547054f4021d51c1 0x43660c601008e836610201008e07a8023700dc986040235138008d0036e60c1008c8036e6041008c003661501008b82b4022d00d984404022b00d984204007fe01a2000282d069e400a0b001d9080100282a06abc00a8ec02988541002a3a00832130400a8e0020c8441002a3600532110401fc387a819829673c297b0a7cc29e70720a78c1c5188297f00a6437041cfa0ac8c29e407be819a32643bd07907bf82ad080ffc1ea2063e41967079e0206abc2b6c36c0aa8c29b406cfc1c660bc078d09e018b372306c8800a6cc1d2d071941f6d1e82c33ed0bb277fcba61905c84bb8067e0718c1f6b0a8f97d07981bed0a0e440a68c34301f63b2d2814712651e6068c90d404666fe0bb2eb183111c001f507da02a3b5f11e32ec06cd7b2e986413653b546e068bc9c3fb298641cba73190763b29e814610b600ffc1b41a2b0a5ecd84b9c064036e91010a5b429390a8d18c01fad0a6e429b7070dded01c2d06407bb5d76e92810a3f802ea604100ba98304c06c94361d42010a9f02a7207edc1ee7079bc036ea1010639c29a8064a81938062d81a3f201a7da984319058d41b3aa96431907e990c6410a5c41c29070ad2fc1861570d8fcb4a041967061d818a8b43ca1b065d6842c10628818b50189029ad601ebf0a9a82a740a6ac1ee10d87528043b61d6010abd828bd00a310504028c40c1) (cond (Nat.blt j 39) 0x10a7e02b6d073e0c00ba864041bb707ff41e6917e0a0ac1f7542a651a0418fb6ec07189ce800f47f000ba74504029d08810a7cd2fcb0ba2764aa0afe429a10a5c47070a538c1bb30709c4e109d9468106fb41f2a066944a92b32e99464152506da41ae3075ac19740654a9101c77081a3f2e8064c0bf400097543041b6b23012c002d460ed0a7b9fa50a9d86810708c1c2112506d941bad06fa028e3ec6543904be0b8c1b682e1129a54c63b0767b29681003a02a210b00a426c0b10a7f5f9029e90ae982a750a9a42a670a9943d01fa107df43cd390b9c1f25073a41d7d12e06899c44197c4a34a2067a81efb0a506cc82bef3ef06aedd06ef82a290fb0a3471071cc44b54b64f84bc4b9a42c61b0763b29281002a660ad0a9883c039429fe0a10f1075e81f7e12b4a02690a7982b829fa0a9c93842ba30a9901f7a0688cb919391fc1f22065e419e707be02881b2f0afb0fb01ab8681bbb0a8983e02811b81c700a2f02b230a8d01bbf313b1e8c2af306e8819a1064cc6cd1c41c3ed9ecb7a04296bfecba69071d398ec1d9fec7a04027606a90027506abc027406b90027354d982a0402710649c02700fd985804026e0ec009b41b7e009b03b661201009a879002690d985380402674ea00286b068e800a1a82e9d8a010098d0940262423009843660ca0100282e06f88023e0ed981804023c 0x1cb753190419e1069f2125d4e813b70ab9800751242e013c060e02a3d06a06b2d18c2064071cc4067e41c7106ee45d4eb81bb500a504ec183706906a0a3e84902a705b00aec42cc1d3c07006500a861204296106fec19af5c1b670a0ec2837065801929064ac1fb7004e42a3a060d419c1a109d50681005421104d814b8bcc01d508810fe2ba150f5e071b41bf717c066070c93c419c1976076c4d8ce0b30ab84a520a06129d4a81527610a0402c4c8182e0600610a3c42a3300cba75041a83e4ad53a4c6d800ba7610580719cd8c1d82801ec2a41bf106007be41c31070981842929076ac806eb43e8de8c98036dd5813be00ba5450418f314292356a4a629cc681063832dcc4241063a5536dce81005a81ca916b0639418e7001c25069e0c841969336003c0ab04a018240a8a53dbb2e99641074a1306fa0283c0049818225150a3943bc2a3b57b536065ec03fb2d010fecb480418e407cdc3fae92010c2be80a0b0029d84c10a08c1be307a064a02929063cc1b2f07dfc1fff063c4068485ff42a3a0e90bd00a6422042a21541c37ba7ec6b041be0070d3b190864106fe819b232a4e406684cac1bff2f60a3d41b7bb54c63b04bcc02e950c106384036e9501003e9fd882428b94c38829fb1c4cba7619041c3006ee84fc1bf54b406bb01b81bef3a8363c65431904bc0c9400bf27b0f77f3)))) (cond (Nat.blt j 47) (cond (Nat.blt j 43) (cond (Nat.blt j 41) 0x10054312041ae20a2fc1d7516c06ef41ab4068a01d2b001c3c071dc1d94ca010b0e01ab60028320a0802afa07391bec01780aac42a795ed061d0580bf002990c011330780a4e02c1c0e957e060d49070dc2bf71261250a2b028225b67706f92e5063a8019508010b1b818ff76d07007fe402ea11411fd00ba87705fbc18330aae42933068c030abfc22310a3c418e606dfc1af91ff2a9001fe207381c8c78c1af806394074a863a059e828ee060ec8bb6ff26281004dc2a145754f0060b47b95d85bc2a702f35270aaa04ac1c30072906d41c6b0aeb41fa8078e01e240688c6a14a8b06aac2abe06fa01dea071a419f306af878c1ab328fe81eb2070b01b6247e426068ac19bd0e456607194794ff829fe096902b01cf65284fb0a59801e300cba550419740aef42cc2f41d700c1c6e06aae6294ca815610a5841ceb10197b065e8006aa0899d36d4e811ed2fb5ff1ac14f50a4f801e2073be9d318ec10a2b000709c1c6212e07f2d5b139cbaae9950e41077801ab4066945942a7e121077e8021d50010b106cc01c79067e02ba20aacc1c3e069ec196b06a815ac19fe060882a654fc0ad81bd849c488d811ac2c6b067c4214c420106ab5cb329d086410a4ec4126128081aa03bc0abac1c380ee0ad06794196e07dd46e401b91019a41bb0a70a0e3b7f2de81065bc196e015bc1af307dc819a1 (cond (Nat.blt j 42) 0x1002b2e079d028720acd01cb67b70acf8287406b901ffa161074902930076f01d2c0aca828a800b8752042ab906fb002dd91010b0942a700a9b82a76075c81d6e070f03f6dd601188075e41a33066b40064063071f02c233c286e0acc02bb50aca81e70381dba0aa881cb27b30aecda3440709427365c00af8018c1881c7b0a1b42b2f072c5ec82b390a1bc2bb4341db90aa840361d4811ae017079b4286b0acb41caf7b00acdc286d07ecc2be40dc8758042b3200a6433042c380a1fc2bf40aff9ee41cbe1a62c69c6941daf076c59961f2592810abd81aed067f1bd41a2a068b031ac1ab1a2735068b81eb81a9943ca1b041a3c001dac06badcba1f6e4e8107695be4287307ad6e57292c12ca314a4c42810a89480185c2c650abf81c700a1882b240aea41e64eba6439041dad0a9d4f0afd802a595c107291e942b2c0a1882c790ae955c9ca1bcc2c3b6f525ec2990c42416f3076941d7f4610953108041ae367d0a390025cc4c1067901eadb93ca1b0436e54a0108752080429fc952a10b04077d0b1c41bef0a8ebb68c4241075f41d7700dca330419f7068899d80078dc28350abdc1c7977a0afa8206fb02a350a8ec1d31070841a2e001e360a0d02af60afa41ca9171074c01a2d001c61078d428330abd41c777780b0f82aff0a0d41abe182bbe0afa001d4c4c1ea65319072994c641 0x107fc8292e176ff9968106e8419e90728400ac060902ac1ce4078901ff00a4b01cfffe65439042aa9ca7e65b041b7e071f819e6b8c542a0419ebc54e63b04006aeae31d0a815a3dbfec7a042aa313b0029028c1cbc0b0e597f3073d4a076881dfc073dd7bd1257b3fb298241b9ca74a06e729d681072d55e425d0820106d9bd9508241542a60b049bae7295281001f01ec1cb40b0c517eb073b40365d101077cc1fbf0a3ec1cee0ab12a0ba7428044a1d0b186c10649b67b1d281071b098fb1fd96c1b9c754a040075074072b428270a3d52c0c8828e700ca61307b2984241fca6109041c6697ba65a041ca0074941a2b5bc12e075bc007006f072a0287a0acf02c2f0aa801c660b0e450b0942bbf0af842be7681cbe077982cb37bf0a9e82a780a9f02aae0ad901d7c077801de20ab8216e5928185b974a055f01d74067d87802a74301aa1076e01da00610a3fa176e5281069fd5b42941d65267268001b01ac1ca40a1d82b380aeec2bbd0acc81e78581cba07789eec2aaa101882070b4a73e7c006b06a0728c28750acdc2bbc0acc41e77541de10c1841ae4328201cb97ba0ad8428770aaa42c787e55cb076ec3729960106c851d96981bf606be5a61cf1c9dca02c6f07b91ca5b65c0a8d800acbc1e750a1cc2b35072ddee02b3f0a1d42c620a2a41ae5081c2a073a06bc1d730ac8c1bb5)) (cond (Nat.blt j 45) (cond (Nat.blt j 44) 0x43d0a0acc81e6a00dba65042ae50a5942ab30b1a829bf0f2074ac2cb20ac8ca898842af90a80acde5d2d8ec10b1bc1d650a3072981ee4079a828360ef2af6790a1982b780adb82b6207df15de10ad86c100ba852046f41ba51bc4af5b55f90a4901d245e007106ad41cc1bb6142be44661bb1ae06dbe14a986c11a6076fc28710b08c2aed0fec95806571d0a811a3013cd7906c178c00eb0ea0748c2caa0abec9e82c68074f81f01c7f07af42d690a0f42cb40a00b2802875cb96109041cf562706b901b63842961b0402a6114143e3a50aef0fe818370aff81d39075801cb806dd83725520106b881e3700cb97504283200cb95704dc01c41abd142aa50a08c1de10a4dd3d260a982c11a10a8c9a0db8208044f979ae5318ec1079c82b7418706ab9c5c1cf6061003843801cf9060c01d3907acc2d3f078e41d8c94ba63a0402e995017eb0adc60a50c68100d9544042be71c217a075c41ffd06c06bc01cf1718943002f02ec1cf40b1c41c4182b074b41881dba642a2a002ec2e81cf3060a81d3300fca65042a260909819f6168079c800b90b8073c42939074b01cad2a4428ca7f65b040060981b1f8d52e98e810b600fdba5042d330b4073b41e2d074a0182d06a8418d0ae98681381ce84c9da7fe6b056c0036dd1010db4208044e654209043c819ec75da74a043e000ae0ad073981e26 0x1072897f82be40dca8480401cc40c10a1e02af4971a60b057e50ae5c681b4ca73a042bbd004c84c41d6a0a3901dee0a1f01f240e70a3802ce70769418a107dc81da365b974a042ba50acdd3141bf507484fb81eed1f6069b402150c4107b54b973a041d7c0a6865ce986c11fa5f4004b44b01d650b3883881d7e00b9744042be00758402e5d08107bf42da90a1f42cf407a8c286f0a2e429ab075f81cff2f606f981bff06f9c288be821d4c60106efd49aa5d442415741f506798188706dcccc81e350aecc30b7071c8183297ca65a047881be806ea80127126074fc28b5562074ec1fe3074b870ad841eb594ca53a0470dc9428042bb106e9c1f23ea7f65b0400ae841a7807ae42c41c94f81d3707efc2baf00b9422043729d2010aeac1eafb4ca53a0400a1a43fc3f81d37075c802e5d58107ac0ac41bb906f9000fd0fc074d41d700ae072c41eef0b5ec2af10b2f02b2d0a1bc2ce6079d428610fa076a42c742ac62b0ac8d30addc2b6b0acec2b33537079cc1f3b00cba610429e80aaf0283a077e0296e5ba0a9a94dc91b16200abe938c1eac22552d8ec1146fc1b3f5f2985a61b04f06f816817a87ec79836508201564428510a0559400f70f6074bd1b550a186c11f42ab003d43d01d2d079b428390aa0a4bc2be90af9d1ad6b87807d53b01d295f55b9060e19e56f17e02c295ad002d72) (cond (Nat.blt j 46) 0x1569070b400a7a45d85d01e2b0a2dc4981ba856875ba63a041c2b0028bf1232b05661ae070a81ba6ec75319043c000a2f45cc5c81dab07bac28b71280a5f42c3f0b7905c02de00a49429f3077981dff0b6d00299054157400a6515041f63182a99e96b070aebc1d7c6ae0db9808041be906da02c2207b803bc1de898a610a053950b02c63074fd4c3d950c64147706da42c81c62dbaf65b043902d81d7c078842c88a8026d06d982bfe0a3da50e986c10af95694016a169327077d81da22c1d2b57052a062e41db726b2361028b406d9028f407b802be40a6f169252ea0e815a40a0841c48d94ce60e986c1008167166075fc1d28062d81fa757356d076d08cc9a82cfc0fc076e028b90a3cc28f50a3e42cfe0b3d81bf5072841e23077fc2be3072801aea07ae41aa80a2f422a20a6dce06ed428e9070800166165075f818b5076e595298ec107cdd6c03e8297f0a7942cfa975a61b041cae5c1c2000ea842055074dc03a1d001069f94f36179d2c15a60028b216013f075e01eb80f50a3b828f20b3d42cf7076cc2dbe0f1073d019028e80a2a81dfc0a2e8f0b0d82c344b606ee02bb00fdb858041eb106a802a2700eca63043b01f7e076bc1c7a4c1d730acf02bf2075c8029d5141141d81d6257806eac3729d60161a9325398ec1dbfec9a040139138075c41eb10b3b88f0894036e1181 0x10a8c46bbb2994e4107e881cf20a2c002e1d501076b01cf207fbc1d672b8073b82c69077f09ec2d660a4a42d6000b9846042c6207c98293c0a1902868073e10ae1c6810770b0dc28ef26594ca73a041e82c3807e881fa60a4b82922070ac1c2e006ac6a81de307c8c58029b50b1dc29390a4f42d600a3f4188193e2cf070e42802c3f1c2caf0b1fc4f82bfb06d07bf4192552118286107e061074dc372a520107e8828640a3b02b680b0dae329ce8143b971a055e01d0ca1c4281001e620a7d8b841bf406d070942928006946901dbd0b4e84e9c14907b0b08c1c330a3dc2d6e07bf428e91a20a4cc2a25077e018f40615664ae07ddc1c79071841f3700a975704dcc1c390acc83081ef606be41f42c200aef81bee07190f941eb0070982ca4073b55d40076ec2935078fc4131006646886841dba0a88958c1c3e063c41df5781f740b4dc4dea5d0c6410760b0d57782e97b09b40076e02d3536f070d42932078f05f42ded0065103055c021d442010b1f9b077acefc29ee2b9072dc1bec065070dc29200140b5985f45f01db507bd428e10a69c2c6917a0a4bc29fd077c028e72c29ef07bcc2bbb076a01b7706fd81eed0a3a43a4b8c18f70a7b44a82c7d074c53cc1f6f12d0b1c418ec0054313054f47f0f071c01b36da7f65b0403729d810dc7548045076a03236079dcda9b9329d4c641))) (cond (Nat.blt j 50) (cond (Nat.blt j 48) 0x4296e1750a7e9606cf41cff0b1e8e06790c2c2182e2112d078b41d760b1a8ab09e018f0074a81c620b1b0293607ee80285d06fc6f81df70a7e55182c3d07694b981b3c0a7a42cab0a8fc2ab90b5f81e2d30192e07ba41ee30b38c1e360acedee420b1ac1dba0b1a5eec18ed07bac2bb306fbc1d27005cc6f86f41df60a7e14073f42c78241da42e52c1ee20b5f42ab806cec1ee8078d42b3a074cca27707bd3e99086410b5c8cbc1fb907ef6a610864107ad9ee81c310061701bb1ba077cc29f54402e1d0810b0e01b370a8e82ab40b5e41e2d075b820b2f8307ef81ee407af82c66078c42b36076d5ed02c647b6063a01ee60aeb81bea0748803c2d6c0aff47071c06e46e01df10a8e41fab075d41dad071f42d30066f42967064a04901da906bd41f7500318e1b81b7077c029660a8e02cbc0b29ad72992810b08c1c390a9e41d2007fdc1cff075bc016b1b61b5077b829f0301b33101f2a079e81cf50b1c02d6b075f0ca0af41c76070d41c6f07b981e230c192552c0b2a8016a1b51b4077b429ef2c1b320c1f29079e42d6a075ecc9caf029670708c19ba071d7a990864107b9001b31b2077ac29651680a7b4906cc0ab01e6f0b5986c02a33102a7b07e941ff3075bc5b41d6b0769c2d81c770c2a231610dca958041cfa076882cb6006c46c01de90a58c59829eb1c1b2e2aa079b42a79 (cond (Nat.blt j 49) 0x10b794ce8287a0b4fa5ca986c1079f01e730b4e43073a02dae0a5dc29b9b8c972a041d680b2a8006406c060066079c4ce42d37079c0286333b2ff079e8bbf65f98ec132f0a5c81baf079fcbb41efcfe65429041f290b6d8cd595298ac107ff028740b4e029be0b1881bb32270a1a829bc29ef428e4638076d9b82631cca810a5ccbb41c6d0a1841c230a6cc1f7f98ba72a0662dcca816fe13c0a1842bc1c3814d903072f02bb90a38d7e663294e813f33f67ad01c601e723282e70a5ac1ba80b6c0b9829b90b0f5ea31d798ec17a82bb2b90329f98ec167c3f4078c41cb776d5f301851a0a68c1e6532f2f30b4a41e6e2f50a6d42c3906ea8ef81f790a6cccae6329ce810a5881be5529cec13cb8e61698ac10b4d254a986c11c1bf70a69c29a35bc0a585cbdd8a1298428108048e079a0bbc1ba43b807dcc293f72d0a48429af0b0cde8877660779803fae501feba769056ab63ae8a8101407dbc29a907acc1fa973f84b952a042f41d2f00850c441e68ec654290429a80b0b01b7d3b1079841f6c0a9d0293857806ffdc995e41bee0a3d0297e2200b1b9dedd8252e94a8173b73e98eca5a05d8c042a6150a410a4a0bb836550201007064f401c2dea0070b7ac01c2dee0070b7c401c2df40070b7ec0202cff0070b4800182d210050b4880102d230030b4900082e62007802d371bf077e02d77 0x107cfc2bbf0aef41f01942bb910190180d3690a7e42dec0b3a41d286a91270a49ccf030b084296f0a4ae529d4e816600695f207ff90ec1aa37f527e43e002b42902b028c2a4280299e36306fd90a81ee007ae8cb81f3d06332fd97e65b04184a0a7d82ce694ba82a054b8d942de80749029ed07f842dfc3265cdb829b106fb81f690b7d8dd4188283d0a7fc2ca307f8c1d2011ec0c8029bf6b13220fec948042cba0a49019e531cca8117e0a2843c4007e0a70a407b0a137207aedf0a0e81cfd06fc509429f20b38848029203353640a7f02ca00a2a1fb1fbdfadecc27fb0a489bf9afc1cac0a2885f41c79001f81e828c28029fb0b1fc29f10b385a865294ca817b207accd802de3073fc1bef42307ef989419c29aaba7c61b05eb5dd9ece1529c6c12f23287b8241baf001e81d828c2881f0bf8f07ac01fbb0a7d429f70ab8c2dfa070f402e608813429ac071b41efe07fd02ce4301dee07fc829bc0a58828fc0b95328042e94ca01ca5e63b0480a78450a685e9d0a0372a1601125a54e63b04d73b07ef4c841e3a985c63b04095ca73a06d729ce8107fcc1cb4001e01dc1bc1c81ac2ab807a941c320a6882e5d4e010a4dd52e60a810b2e01d700b2c8bc4355042010a78c2dec073bad3260a810a5f02caab8c975a06d725ce81072d01e2f072b429a8075d41ff02f6854a61b040067063)) (cond (Nat.blt j 52) (cond (Nat.blt j 51) 0x107707bc828e507ff42a370b8f01c7f076fc29ef07d842d212c2d270dfb41d2fb8ca75a0429fa07a841de736873a6310a4f8286206c073fc00e20ba0b90b60bc0b8e82a3507bc01c7d07cfc29fd0b8e0eb428ed0b6c41d429ed241dbd07bd81e828752c1d38472541db7101d3c0a8941ff716a681dbc077a2532a0e810a4eae365d68120db81e7e0b6c46077907dcdb1e986cc19000e00b70bf0ba0b3076d02e353aa0a3a82dae07207bb41c7a0a7a860b4881dba0b3f01ef30770a1c88074d51bd254d972a041ac2a2d0b8d829e707486d325ca8106c0a7d0bc81e7bcbea85a041de006d361002ec2cc2bc2e330a8b81ee9071d81f380a7d82e313a60a3982daa06e0a79952e5ca81076d433428bb07fcc29fd162076d01de00a7b4282fb5d972a041e32079dc2daa0a4d01dbd07b3650a6f06b1d002c02b02e02e2e2c036a5c413a207bac1bc286a0a8b02cb00b8dc02a584c1070809d01ee40a8a42af70b0b42c2b0b0a429770a4cc293f076e41be10d9753804369d4e010a79c4c97e42973362665141c6f076bc1f310b3c41daeb8ca53a06e3254e810b6f118f727d96c1139074ac29f4002a02902a41ebe3333740a8942ca90a7ed98c032e94c10a0810f50f01aa57f743e46006fcceb41f722a10aef800a60a20ae0a50a707af0cc4cc02a230b29c1bf826c42c0abbc1ee207ed41f6d 0x4447400307d880081eed003b43a42eab3b90ad802ab8061a819ad0b3c82aae282c32066d420b4b12f818ab076c158028a04e00b3e82c60076f800ec0e60e820ee09066d02c312b25ae066b02b3f0baa92c8be840b0fc2c3b0a1f41a21076f41f3a0a5dc18aa37b067c4187fdbfc87a041f64c86f95b0400e30e90e80e5066a52bc2aa610abd6ac2b3c0a3d12f01c2d061f03bac953a0419fd067b42973002ab007dc818640acd81a6a3a506fd81bf40aa8800e50aac42ceb3b20bbf0186306ba42b370a3c4e981c2a0039439020b0a819a52ab0ba8c2cee06b841b762b3003902f83a438c2aaf0b3a42a7b066902aa52aa0b7f8ec02efa061842aad37a067ac1ae01ab07ce41ab1a76c95b041ae6068e828ee068fc00e00e50e80bc3b3070c81efc0b8f82a3d07bd8a98280287b081e37074f429256e3074f82d234780a8cc1d650728c29f3002fc3a039c2f83842ec2e3d3b20a3c82db607a07bec1fc287a07bd4da8eac2a3c0b3801c314650a0802b2868a074401d3d4770718958440c2e650a8c9ed82d220b3d82bf81601ae0a5802e8dd58a4236c077addfc1bf37ed632071a4182f476070ac1faa0afd9fcc183b062002e82f43981c304640a8c42d2113f0a4fcdd028e707ffcec5cf58d029617b86660a7ac00bd0b90e53b0602e3b07be41f42878381d3b47507181d5298ac10a3bc2db3) (cond (Nat.blt j 53) 0x1062980112078cba75190400ca6b5002781b6900216b10d9000900b28000c40a0cc0103091b40101a41cad00406a072c40101bd846800507255ab401419924f90044818b10054390050650610060aac40181806a401922f200613713d079a801c4d84fc1eb1008065073f002818468c0242f7e009069060c00201a018300070680dba948040141981d260066dc42f00569b43300465a776003642b690025c1afa004b1879b0621283c25c286b1c4073bc2d710b2a429f50a8fc28a7078dc2fc2a670a19c5cc059769b282b660a1a81cee0a8f830a7d02ca20be00a975504012955731912b3de125614402868073b01fae0a8f040b5b81da74e1076b83081e383b62c1e3567307bbca805004a964c4904954559078942867073ac1fad0a9ac8f02d730b40ad842865068841daa365075cc1d42a67004a449d548e4dc1230a1981cea07eb212e98e810b5ac8e82d7142a0a18ee3299681b5ca63a043b26120107ba41d6706dbc1e2f0a2b02a6a0165493849052125c3f91346123302e3e5e6073d836ea4e0147a7fb2a17684240739002a54c410b1dc1e2f0bd9c2a73075f8eb402150081061bd2dc1e2b66942307288bf4be01b33668060d801530a2e4024ea0020fa001cee00303d802994d4100a0bcb802c2cf800b5c0283d43c41f2b0090a9ac0202a6e0070acec0182e6f0050b9c0014ad40 0x10020c1e8180e8000c288194e84011307c66e0041767a529d4a81004062))))))

theorem ok : empty (outer blk 54 700 55 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 54 700 55 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v310 : CC8.value h 310 = h 1 3 6 := CC8.value_turn h 1 3 6
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
        exists_eq_left, v18]
      cases h 0 1 2 <;> cases h 2 3 4 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 0 1 2 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v310]
      cases h 1 3 6 <;> decide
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_case2Proof
