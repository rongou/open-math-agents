import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1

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
  ¬ (h 2 3 4 = true) →
  h 11 13 14 = true ∧ h 0 1 2 = true →
  h 10 11 12 = true →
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
  ¬ (h 2 3 4 = true) →
  h 11 13 14 = true ∧ h 0 1 2 = true →
  ¬ (h 10 11 12 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro p1 p2 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5
  by_cases c0 : g 10 11 12 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 c0
  exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 c0

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1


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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,false)],[(3038,true)],[(18,true)],[(2748,true)]]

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
  (cond (Nat.blt j 20) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x10058029884201004f81d884201004f029484201004e825484201004e021484201004d81d484201004d019484201004c829084201004c021084201004b81d084201004b019084201004a82cc84201004a028c842010049824c842010049020c84201004881cc842010048018c84201003f814c8420101000fedb40406ce00edcb50403003b6e901002b80372e80100800edb960401803b6e501002a0032ea5010000002fc100edb84040300372e1c100284032ea181001fc032ea101001f4032ea08100400dcb77040000009f040372dd41001d8032e9d81001d0032e9d01001c8032e9c81001d403261cc1001cc02a61d41001c402a61cc1001bc02a61c41001a0032e998100198032e990101500a98650404c02a618c101300b97650404402a5d841001980321d8c10019002e1d8c10018802e1d8410018002a1d94101e00a87630407002a1d84101a540261d9410184c0261d8c1016008765504050021d94c100d00987470402c0261d14100e008764504000000df04032e8c810040098737040000001f040261cd410040087637040000000f04021d8d4101a00d4325040600290c94101600a4323040500250c8c10120084323040400210c84100e00743230403001d0c84100a0064323040200190c841006005432104010010c85410000002bc1004321304000000cf0400c84081 0x46b83b6ea201008c03f2ea201008b83b2ea201005ec3b726201006983b6e6201008a032ea6201005d43fb71e01006803fb6de01005c43b729e01005f03b6e9e01007f83f2e9e01007f03b2e9e01007e832ea5e010059c3b721e01005c83b6e1e01007d032ea1e01005b83fb6da01005b03b6e9a01007b83f2e9a01007b03b2e9a01005983b6e1a01007a032ea1a01004d43b71da01005803b6dda010078832e9da01004f03fb6d601006f832ea5601004ac3b721601006e832ea1601004d03b6dd601006d832e9d601006d032e99601006c83f2e9201006c032ea5201004a83b6e1201006b032ea1201003e43b71d201004903b6dd2010069832e9d201004803b6d92010068832e992010068032e95201003e83fb6ce01003ac3b728e01003d83b6e8e01005e03f2e8e01005d83b2e8e010038c3b724e01005c832ea4e01002fc3b720e01003a83b6e0e01005b032ea0e01002e43b71ce01003903b6dce010059832e9ce010059032e98e010058832e94e010058032e90e01004f832ea4a01004f032ea0a01002d83b6dca01004e032e9ca01002c83b6d8a01004d032e98a01004c832e94a01004c032e90a01004b832e8ca01004b032ea0601004a832e98601004a032e946010049832e90201005b02a484201005a82a084201005a0260842010059831c842010059029c842010058821c84201) (cond (Nat.blt j 3) 0x403ab33798643290403a936e87643290403a7fe543290403a5d9543290403a3a9543290403a1985432904037fa65432904036233dd98761904036033ba9876190402bddcb951904033c33798765190402b9dcb941904033833398764190402b5dcb541904032f98754190402b1dcb92190402f7a98621904032e32998762190402abdcb5219040325987521904032398742190402ed98642190402ff98732190402e998632190403208763219040339fd43219040337ed43219040335db43219040333fa43219040331ea4321904032fda4321904032dca4321904032bba43219040329f943219040327e943219040325d943219040323b943219040321a9432190402ff98432190402fda7432190402fbf6432190402f9e6432190402f7d6432190402f5a6432190402f3f5432190402f1e5432190402efd5432190402ed95432190402eb65432190402ae2a9d9876090402ac2a7a987609040229dcb95090402a82a39876509040225dcb73090402a427f98762090402bdfe432090402bbfd432090402b9ed432090402b7db432090402b5da432090402b3a6432090402b1e5432090402af65432090401f1dcb91090401b50fedca80401e00fedba80402620fecba80401bc0fedb980401ad0edca980401b80edba9804023a0fcba980402380ecba980401a50fedc880401b00fedb88040 (cond (Nat.blt j 4) 0x1012e50ca442c1011de1e548281011d61e544281012d9ce484281012d18e084281012c90e084281012c10dc84281012ad0c9942c1012a50c9842c1012a90d884281012950c9442c1012990d484281010bffb65da41010b76ea5da410118b72a1da41011836ea1da41010f90e7b661da41010f10dfb261da41010e90d77261da41010e10cf6e61da41010d90c76a61da41010d10bf2a61da41010c90b6ea61da4100ebff72e564100eb772e5964100eaf72e1964100ea772dd964100fc7b65d964100fbf725d964100fb76e5d964100faeea5d964101083b61d964100ffb721d964100ff36e1d964100feb2a1d964100fe2ea1d964100fd8fc7e61d964100fd0fbfa61d964100fc8fb7661d964100fc0faf261d964100fb8fa6e61d964100daf72e5924100fa8f97661d924100fa0f8ea61d924100d9772e5524100efea61d524100ea6a619524100f80eee61d9524100ef8ee6a61d8e4100ef0ede61d94e4100eeb721d8a4100ee0ecf661d8a4100ed8ec6a61d8a4100ebea61d4a4100ec8eb661d94a4100eaea61d0a4100eb8ea661d90a4100caf72e0ca4100e97e61cca4100e8f661cca4100e87261cca4100dfee61cca4100df6a61cca4100e80dee61d8ca4100ee7fb50ca4100edf6e90ca4100ed7b650ca4100ecf6e50ca4100ec4dc661d0ca4100ebf6d90ca4100eb6e990ca41 0x1016ca1dad52c1016ae61ea52c1016ba1daa52c10169e61e992c1016a96961da612c1016a168e1da552c1015f2172e8e81015fe61e98ec1015f661e90ec1016815ee1da60ec1015f95e61da54ec1015f15de1da50ec1015d61e590e81015ce1e550e81015d9da150e81013cf2e364ac1016b5d0f24ac10159a4f2e8a81015920f2e8a8101589cf2e8a810169610ee4ac10168d90ee4ac101685d0ee0ac1015fdd0ed4ac1015f590ed4ac1015ed0edd4a81015e590ea4ac1015dd90ea0ac1014d661e98ac1015ce50e98ac1015c610e98ac1015bdd0e98ac1015b550e98ac1015ad0e9d8a81015a50e9d4a810159d0e994a81014a94961da54ac10148e1d254ac1014861ce54ac1014fe10e54ac1014f5d0e54ac1014ed90e54ac1013f93e61da50ac1013de1ce50ac1013d61e550a8101385da60ca81013c61e58ca81013be1e54ca81013c9da1cca81014ad50dd8ac1014a50cb586c10149d0ca986c1013a93961da546c10138e1d6546c1013861d2546c1012ae192546c1012f61ce546c10129e18e546c1012e61ca546c10128e18a546c1013d50ca546c1012e12ce1da506c1011f618e506c1012be1ca506c1011e618a506c1011de18a4c6c1013a50c9d86c10139d0c9d46c1013950c9946c1013994e884281013910e884281012fd0ca542c1012891f61da442c10119e18e442c1))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x106541080505eced94109042a1cca01732941b04067a46e000006f04afc3fb662012fe5ba4662780fcb98804025d94c12a03724f252c4604b222433a5e40fcb648068ee58a81a3b652a042afb65486411aa1a0bad964a056a7b658864100be56e43fccb7b65086410095433044a46a429950e010a76328056fee9b656c1326541a07b6550641017f772fe62c1017bb2bb6e281017b32bb6de81017ab27b6de81017a2e7b6de810179b23b6de81019a2a32e9e81019999ae632e9e81018dfa5ff5ac1018d725fb5ac1019ab21fb5ac1019a198e61fb5ac1018bf25fadac1016db23b6da81016d31fb6da81016ca9fb6da81018fa1fb65a8101896e5f69ac1018eae1f69ac1018e18ce61f69ac1018dae1f65ac1018d18be61f2dac1018a18ca1f2e9a81018c21f2e5a81018ba1f2a5a81018b189e61ee9ac1018a989661e9dac1018a21dbb56c1015e29bb6d6810168f2e3656c1016872df656c1015ff2db656c1017fa1db656c1017f21db2d6c1017ea1db256c1017ba632e9681017b1db2e9681017d21dae96c1017ca1dae56c1017c21daa56c1017a661e996c1017b179e1da616c1015a72e3652c10159f2db652c10179a1db652c10158f2d7652c1015872df592c1014ff2e7552c1014f72e3552c1014ef2db552c1014e72f61d281016b9972e9281016c661ee92c1016d21dae52c1 0x1ba6d43b05ba57ec49c32d94a01eda621904321cca010fc1b41bc0cb8758052ece86e5b692c163c0cb965806a59486410138d48c00001fc1072075ba9d95b05ac44fc19432dd92015303ae1b21a466c46446aba8d94b05daa10e81012f54fc485f6f53796354210d2447f6eb6552815e0003fdd3ed241b49fd8f5995bac029d910100a874604dd58c53a4cacba41992e55fc1f87f488491f7298856f4bcbfd98a06eb661281325221282a10c201266436510a07f6544241003dd536f62b4e33250620604b35791791c1e02881a87dc1b0e9c1b4029d888100a76240468d7857e41f41e49ac1fc32e1ce01632cbfed8a06cf61ca812fc003c4f6e53696253f1714bda4ad4ed4ffba7d95b04029d49013119c1d82d950e010a75438041d83dcf8d78d6e56a4188029d848100a762004029d8c8123c4701780600cb62080509edd7652c1b6d752a0432dd4a01d75e94b0470138000000fc149adcced7dcf8d2bcbc4be4e311fd5958ad884db58e9d4a810cb7638055f4032e1d01cbfed7a0439c1a32ffa6281a6b752a0429950a01fe954290578f5dba56c13b6b3d762a0404782aa4744b45604ea4ba4a847e5002ea60412a144000013c16aa32e2eedba7659057a503b52b7bad973a04d0a76438044d4bdc5b76d95b05b0fcb7680580b9429a3b752a057c0013141a00d9545068ee54a81) (cond (Nat.blt j 8) 0x5bf14c821d50e0198a653a05281da14c9906c1532761b041d6e35d4e81975a64b041d2e365d6814fd00ed975075d7992c1015e81ad1e15b8e8002ea60c172569e6f13295695a900a743005388baae9f50ec1b75da4b041b5cd97d032dd4e01067753a62b0403790f172807107d0b41e342f22f46d6ed4bd239b95da4b0400a556537756156f5715b35e53c1fc38c3fc1bdd84de43bdbf579c1cdc98e0cb954805199a74180c07a0b10cb874804fa46fd0ac8acff48841d50c201dba654905b9fb690c2414b46ba4f073ab65da4b06e17692c1a954219048b41c032150a01d96ea4b041d323659681015941e41cc2dcdb419d4e4dac38dbe83cdbc432e61601396e0036e54410cb95380432e54a010cb983804fa19f96d97905a05900365954100d9657041981a802e59401983a62b0498a54e98ac16b30cb832806e3650e8100ed945051e846403bf67567d67b3e1985a62b04181e13a014a4cec2cdba8cf57525535a9852190654a906c1952a61b0432e14a01b85d43b04214c82011988c7af6e90424106f326410a044c7b69906411e62990e812fb013f8cc02a1afccc8c52a4ee00da4310541802e1d50112c00da63507b698424100a643004bd40000005f045cee1f596c100a65450418939c79404f432607e6b53280feda9804e9d8f4dfdbbd3bd3fddb801d8c8010763208065698ca81 (cond (Nat.blt j 9) 0x49360778060d06a41b58e87a15987a432e18e0136d2ef3d6c50d96e54b04db7d963a041918ca546c1666dba9519049cc00661765260b44b076c1b962446616533c77e3b84d8c11817d04e0691ac802a5d08133f0b8743804ce1dc0cd9d80182c1a106519f662270dba9509076ea552413ba36487a943a045ba9d54b0400600a864380453602e2ed5421904fbee1b552c1ed9510905837b03b65502411b617e326540a045fd61a0b86d43b04e8540029161664a073c1a95f443613532c76e0cb870804ed432e1ca013267304744f47fc5fe16f5e25e606194cf00254c8010053202040194c801333ed95319076ea54e4100d95350765790ec1060c3657b52c1006531004194c42012365a42aa52a0c7631807b64c42416264ddb2e5681373dba8659072e7f92c10cb8628042a18ca0186b943a04006f00ed95504ef8036615015b13e35ab5ad5bd5ed0bb0654bb4654333e513b7696fb0bf7720cb9828041f42982a45c42b01f01a879078003b659411726038c32e58a0163a98a652a048a41fbb594864173007f566368b8d543a05598a743a0403b551414f7b95d43b05b6a800ba74104f09532080421d4ca01b75d43b0480a6dba6409076e990641327640a0549d9068198a732a043eb29f50ec1768014acde6e9f592c1224dba6109058943d9d4a986c10028fb69952411f442c6e20ac069 0x43f4bb9df99f8613b1687fe22c0feba98053c5ab432dd0e010ee9bb52c11705bd0f00fb1ea0eb0ec0034c8a53987b19b92807dc413b5762a05207b84a217c1a213f7f242a0e51780f72ea6280f81467e677a67a00cb984044d858c60be6696a9385bd00f14404489d3907a85d89f92805e83d4ba19b11f87d72ffb66811384fd7b517f13c7ef6250f50cb98480661298ac17e100eda65044c42e432e602014e756f6636a398a320a040298c9c132b985a63b0421cc8201161327641a043bc58e629d4e8198a642a076e9d5241ed6421904182ab75d64b043d401e563867667846817c0f800ed953042a46e47999cc18715694f34b14a31e77af0609dd8dcd5bd47f0194dec18737a50cb762804e8157fb4781a817f1bd00ba8750403fa554100a87220402a1cc8137a7bc64fdadf610e810b864380403b611415a1b76d43b0441620c73208047ed5e71f618e811fb24c894b801cc841947eb657a52c1d95fe4b0419078bfa5042415f40b8632804f8cf8761b90ec111db005fd429d86e54b05c3b63b4c7d862a05da400e20741a44be77a1e76221661b27f263247407566217336a7ac25fd95321907b54c86412f0104d0d00d5430057bd08c3e17b7d943a04ec80060cd7f41bd8e45fc6fb6ea5964152e0bc4b87741e162c46e16d3647a63e00a96438044fc6adfac32dcca0165199ae08366)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x402a0c441098310804010c40c1541760b07fb50424182a541a06ebb50e81ba5d64b0663ae96817fc0985318040294c441001a4f4f96e5062b55d4182b6e93217b2dfb5ac1fed621906e9f58ac11e8fed65490402e9d94117c338062c1399f81cf94f8193f0064215041e8035908016819257ec170bad653a044ee569cca811647f8060984d04e54dd9068100a7520060a94c6817e3ba5d43b0406c187f23123e0639d7855ad4ad3cd1cc1827062ec18b9409857cdca48d1794dd4dcc187066b6394ff22618becbfcbf513d7a5c8c9f48dc9ec32d8ca017fa3a05ee62e00b7622043b2d8a017ba4edb610e8144058bfed9549049832fb6628162c6aa37a274a7b763a049d7f6550641d95410907b3f662811a80ec87380429cc82015ec00d230061c488d39402e9d8c15b246423236663c26b36462a062e14f1fe17902dd50e01a7b752a056e09b09a818ea3705e86225fe00a7320048d0c95ecc9aaeb610e816f4ed8f94b072fb61e81005060b7fb69da41062a0af2eb6a1e811f9edaf98b053b806a56796756734ab222788d0f6355a152b4f94f12ab4c3a8598588d7e31f798a760a046892b069911ac16e1211690ec7fc0ed4340ef1c18640618ae9f596c100ba743040329d94198a752a047dca6419043d005c8b55e93a87c19c92907ec813f2a45247bc4a61a01a61637f642e17c0fb 0x17aa77c231064e99b8e895b96060e07aa0ca986c1003a82a60ca014b30b9832805d06e780260c901269064cd7855dc18a937d339361735061fdd8c7fc28428d5a4eeee9758ac10e806189fc87a018aa82a751a04506300ed645041d9042011bc0742b6b75d41b0400fd07598cb75a0402a1504109854380400bd066e019210a323f064a5bcd8fd5b4dd5bbd3c5cf5ce41e82c94fc7d41d818293b11bf542761b041d1a1b91ab00a743204183360a1c1bcca95068183a542a041a4f32a410a04c9d84281ba4d61b0418400b507b06485595cc54ddecd8dd3a418f973536d0aa06e06d4c6c941a4066b95597060ac029d4c011b9400214c88137d2000b23c1e018fe56272e5347b06344e6063d9cc8da829c1ac1a901af446848d1b901bc7a8e986d3fb2dda4153f72b5310feca8804182c060a9b9819a900a932104183900a8321040260c9815150c9832804260c82010618dab53ffb5fd92c155ccb586c1572bb5ce810ca31080565d96c182d37100a5321042614ca01002901a818f05347205267a26264b8063a1c90cf01e5d73fb5906411a085a743a045c4197b006431107fb58c641ba7d63b05cdba631904ef16a818606192206b01b63721a07fa060ab6e9886414256b30750087320042c85d818260e98328041833bad643a06eb5d0e8182a741a053b0035d04c1fed6109051aae8f586c1) (cond (Nat.blt j 13) 0x16fc06b007643404ddcc9a9db656c1a76b95b04036dd941fdb7659041e1bc418818c5e61f2e4e810cb963804032e59014b400dc8740432d90e015e0776db6421904bbdc9f658c86411e20cb28ddb86419047b807e03766345fb3f6ea810ca8638043fb21e01a86d54b0723b65a810c864280406e7363543b2a1e010feca7806a32e5a81ecfdb8a047883b218e01dc86419040136832951b05ec4d9d8a5f8d7cdaed5b5eed7fd8958ddfb41e41a306f3db7321906e9cc8641067cc2a1cc2010ca8738043b2dce01328007632204cd8dc5a0fccaed98a04bcc3b29ce013fd6b1db95419076e5442410cb973805190cc05869f2e5a81db964190402590c81839642a0432e50e01426510a076e508641739420a040121065066f118cbe585801cc84c10ddf0cc819ae6a65f45f032753800b9832050061a43aca5e54395231b21365b54fd1640019b9062553067e4a20192e7f87bc7ae263065b0a81a817e0ed1681cc04d48d8186a1f53f283a642a047fc18889020650b1003f019f772207a37695a643a043fa60e011edfd64219047f8db43a5d4e01003ddb4392ef066c0ca55d579cbf86209061a7fb65464106280be93b8900197d0098635040218c8815d0d4bac19ac1cc955c59e578cbe802a5cc81326510a043b660e01bad983a04186117b061e4bcd39cca9d86810019a800873220418fc (cond (Nat.blt j 14) 0x42f8fd81c97e4dc4186f6b36a96b9069dc2b83b2a5e010aedca86590772a552412aa5f2076310804014c40c10a9531804ad0182500fd94507b2ff52c11b286cb43a043b218a0100183a3f06ae061901f02c41f832a18a01c86ed4b06a1ad0ec10c863280401b90fd060d4fac1a656e906695dc4eb1cfd7c419818a1067d81a91f4f831db656c13be3f800db8760491f6069ad3c41a774fd5f776b7237e77757af7ab065dc78148c8c8ea0da6b842a04f1fa3a2392b9032a1b0441d124d4556006d43e418313e706985b9419a176d3a86a90618da94186d061f40260c8c1832941b041ff6e4c864107d06a8c8b432dd0a01b7d984a05eb87d11068c069432dd82011ee3a736400cb76204187c5ee7620076321053cd39c196d7a57a17bd00a632404edcdf76dfe52c11a54f7a6b843a04dd831d50e01b85d94b052829f2e16812fb0eca768041903fb1da01c7ed95a071fb61681fed91090614b646c10018267fc3b266a3af31c996e1a8818383a711ca1c9123a64bab76d94b05ddd3969ee50e813be1713e02f616e0070cac88f4ea031d8ca017744e2019bc182967d07100b9535052f8c897c802550c014e307506edb9410904e94066b060959e5a9c8b4ee47acae81b01b52c4015040c10b4005d5fc4e9dbed6b52f4036e9d817fa63e00da8740599c1821675060ac19b00b7069b801950481 0x162b323067f42a1c82010ea872805ca58c681729510a06a1bb56c1316540a057729310a06e4f546c101ca818e47bc66e7207384782b53036dca8b963a055f55fcd0618c006af9ee99b1cd91d8a56e43a0e6009765504025d44c16680a87438058b5c9418bf6ef46616119cca546c1267327410a04499b8c18670b9643805906542c1001ab622c7b266472e46e0095415055950c4aa9bfc18b96fb46016f43a2a657357562b2a9060e7fb659641b96d54b069ee58e8187b963a043a9cc60100a7324069dbb56c106783fb544241627b72d51b04ad43b2dca011ee001aeb06bb4187c4327a66387227300629818b816421f88ad9188fe109c9d030b2a8b953a0509447a95393771ef001aeb06ba461627e03f60b1db6321904187942f4246f1062ade8d8d418a36e77a10f30a712d0a832080402a1cd015630a70f400b9636040061d50adbb418a777f631061fdb8c18b1061094cc2a4ffc3ace842ad0a03bd58d9c401f812313c061d10a81aa472806791ec0fac036dd5416eb06295ad5be5df41aa50a4062bc036550c142100db54705fb5ef54ecfb439cc4350a9066dc29dde6e57506c10ea3002e550c10e80ecb97804019504013fe1a207a2e1cb5ed4b058812da9db2d6c100dca720440ac442b832190601c86ed5b0400bd00763260419ac06198ff1af81878062890a81f002e551416eb))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x53d459c036e54c17a406e9c6b05eccf402a18901069a441791a64f927f37a33e829541a07fb55064101ae17d93c05886892d0193677a4bf0855001f300cb870055821ee50e8174006cd1ad17c90d13b1ab1e80193a7bc069e11664069b9ac818326e45f4009864704186977b06ce47bc1ba4fec8659049ec3c5ab03988e471a60e212d36f0638bfb2e56415f30ca7318042929f2e1a81841950b0429818b406989cae106815a900193200db9430530e22af06394d98ccc5aff6e55241db9f54b057ac18ab0002e50c8106394036e514100193d6a55e3425771064adeb41a69db95219058d01a3e6a206cdc5a0183a06089ad03b20ca012323650e8106380036e51c10003b26101268fec95490765bd52c15bf061fc067c5ba3fc0ec8728042d59dc1a2f06f0f60c4e8cdc4c86d43b0418b401db55cd6ec187f00be4cd321b552c10b0061f42bd6e43b2e620176a001af726d063a51fdfcda9418f373777d068e4025485416243f347b5b4064919d16c92b03f8fd01a2e672760063e9ca9cf1db92841afa76200db961076e5886410621630790cb9728041800258c801061d832e4ca015b1075db95409047b96d43b0418a90629ccd41d82914ac1dc1e0212a12b07f2360a53290a70a60018e047606bc848829c4901e01e40063a418bf47572d7332a50ca8728043b29ca011340098002618c41 0x41b60066c019b206be9c899814e8806ea01981abc7201ec56a1345290c1a7e114ec1aa41422e65d9901924001af97212c19b163f06506aedbfc1b3f066bc1ba713300a8622040298c80106a86eb650e813ba1e856652506cc4036ea14100dca850419b047c7e8066881d54d0029d94c17e306f98798b806e43b298a013b53b73a2fecb949041933a6cb95a044bc284b844c807e3065f41aef6f76351e106f8857b74fe6370df96e5b652c13c02ed06bb5bd58cc6fc37b54fc52d17f7bd2313687980658dfa41f58dc1845c018f70e906aa5bc4e8002e1c8812b9069a89363001b752eb06ef9bcd8c46f54ad3bc19717b54fa63306bcc3b6a1e0117c4727be065e01ad3fc1b78581aac6f0301bbf1af0ca870804032a1c810a70ca8328044adcbdacea3650e81a8b943a044ac1d44b053b00d8bc18f3063bc197b67d52c11a21a11a40c3e438802e37b7065c5006dc4abc18868468c3e069438658b546c100b845182e46e81f42e019253b107e001b6a2e07b4065b9df83bc1bb36e86261b25204e406599ea93bd8a01ae8172468061301aa26e600863200400000bc11f67ae4f306db0900db96307f6e5964100db965042cc2c81bc18e91ae0eda728043b69ce01a7b543a04be9a901d018fc063e83a55f83aaa1b2d6c1065dc5f41a0c0f900ad9af97f001d8c901069ddaedea4b84de0df81963) (cond (Nat.blt j 18) 0x5296169cca8100dd4182506e952f92e9ffc19f162dfdba769041be07f606a81c801ae00c98438043b260e0100c983204e85106d843fb20e01db742190579e0e9d0a812ec46b00187906cbdff419e92f1101b6f47edb753290402e9d4814007fa5c1bb40679b6e98ca41975a63b0494e806b801b780cb975805a94186107188192bdba4219050ecb00db975041a675b730e43c37c43e4f206cb56ce61690ac100c9852043b26160163b3f6e6810019bc00dba650419bf5001d4c94106d80a88192216253175b643a050c8036e9d415a6068f96b83fb2620175a643a07fb2d9241fdba64905d72d8e81ecfdb7a043b1d4a01001ba07e4066c1ed81ab0061801af62b8068b8182e06df81dc1b34789e018f806fed2fa5d690ec1312f01aeb06be432f542c2f752620be0b00ba7570569003317e1066b4183d06bccad5b06aecae018e30734282af4ab5ab2b70003b2a5015abecfba9a0729bb52c10c97528043fb2160185ca62a0508c1af2014ec19a54ff4b33fe98a632a055c83b260a01001bb032606c99cb99b01c81ae872c0681f84ae06fe52e41bb453b7e6601aa6066f802a5c88137e37f305a4f9819e95f73aa2c021cc9814b10e87328041ae15b35bd729541a04a981c8c3a9ba6d54b041aab72a941a05ca9906812aeb550e81fed941905dd56843ee593546c100e85994e88192900be8c (cond (Nat.blt j 19) 0x106e80d894b41ba6061b81b24062e2629d528193a752a05eb92d432150e014b2985a64b0400770c9853805ab81ab45ae063801c2406de8183a33c06ada14e98ac100ed818e206de01866068c8ce9cf81b74241be6062c01cb12fa5a94c1b3606ae18a053743ed4af0b800a6420041b7d07efeda649041c790716f40724f5073561060f81d02a98b0d36ea75d62b0403b23d8901ab406ac8186206f881bfc062f81b74068b8cd8bd96965d698ac106b00db97104182c0cb7548052fc19317e33b806fec183106bec036e98c14a56e40753419b4066c29d7592c1db7f64b04206a4ed06b0c183606c3210a22e214600806ab4bbd2ec183b0689d2881c81ca432b32e06af4192d4b07bf3b4062dc1b6d32f4fa3e006dcd48529c03aa0684eb0690ed985804183306907fc8eda7a07fb698641edaf64b05df263690e8100ba15dc19267b83ad06a9018b006d98183406880ca1cb01b62dba72190480d1e9ae4321d0e0138bdd3f11c419a847f00e8419237b52e53aa00ba7470419726e0060c019fc638341c7906fb01822069f81bb0061e80190c5413b647852c3fa37706d9edf590e81985a32b0486d2f9c4ab0609dd063841ccae97d40063f8b812b12855bdec01be8060b019f87fe069e819fa061d98a8af4be0bed1e419a285a643a0402e990c1470471cb6fd4b0549d902813af064f026148201 0x10169df527781a37b97d65b041c20070c95b4cd4042306c94192f06f94e9c3070941bff53456c0d9753804ccc187e010846064b56a02e41b2306dcc1be33a5062b419a30744974ff07b36b00eda94053078710d54c55d80063e41d90c201087430804196d7330019285a30b406ef8e801c68061f81b287a866e0aa42c06fb01b6e57e5346f0062b01a7c063d8197e0be0e20ab0bb56543106fe01a2e067490cd3f9300ba613053e53cbfb2d864136473a642a055cd5bcacc19ff4fe75cb64a050d03b1d4e010e200fd818a6070981c606a6064881bb837a973a62b04bb01b6757752d6e906810187f0b153653a56453e06ef41bf10689c18062d3df6dd4864106edb97549043a0600fc81b7200a73210598c1af306d8da8418fd06eccdd55cd4a5b9418eb065cc1c3b064142854e81bed0688f69cc86411909f6e8c86414f1193b41a53982bcce727b69e810674f50e429ca93fd59003ed06cfc18f906ebd9f418020b6682b41f9994198e9cf019f15b9491b8018f806eb8dc01c38061b81af877863e07a06cf894ee06bb81b6c77406ea81c360ee1d3f42cc1bee067c97732a61b0509ff6e986416380aa07b00fad08f5950864108754280403e6070a81b384f60d3a13b4325d4e0162f63b42136300f93d950c24177306bee63695281dbaf65b07b6bd96c10a007163864dea9cf58ac10018ea))))) (cond (Nat.blt j 30) (cond (Nat.blt j 25) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x12448c2f11e04b51e8dd41a644765b81220f25350e66ec1380be46301bb56fd5d5cc41c3b069bd4fc2a01d2e070bc196906ffcf85f94f881d2c063b41c6d0729c2c018e33b252c5600ddcd5916dd30698c1a3f47347953a062c4036e9dc16a606cf94e84c4183253b06ed01c240f7403e42cc043b6eb0a60659c1bfd3bf5bd57372f0729c18bd063a418eb064d41ca5066ad3503894c81a2953f52f1290ef00fed43054ba6fd4b0518dac44a83faea201eb6fd4b0406e65b856e6a8065881bf83ba7be44eecead4e41c340a106b881b687e406ce1ca818e606ad81930072c83f03d56941bfe1819a63ae9b6d2c152c067f54e54b94a43a403f59141274ec7fd6b05d72d0e810fe016cd5a5c941c2f0698d4cc1f01c7b7675385ab1c3b25d601068d81a3246600dc975051ac18a3c75d64b054b0182452d06e983eb6ebd92c10f8016b95914bdc801c2a068f94b81dc193806fb8ec018bc070f01c760dd894cd698021d0d010e5068c518519c187f677675529070dc48028d4a95e81bf3010a81d4193606fb0eb96b1589bf818b6064901c7407d065eae9b592c1ba6da4b053fc1d419f652c253f02803d82f15dfb5bf52c106fbd9f54803f006b6064c81be83aa06ce1ed08071c818a806cc9ec99e02d10d81bf65a853e6fa062d81c36064801c7048bf4b44409452d070d13f4cdd0f55bc1c22 0x1073bc192506ebc182f06e841bef6255bb77773b00ba76104193206c881cac06488197c068901da0072901c7e071f03b17ad0c04c4192a73006f9a4f29ca817f354b1c02990941127577071d01d908201cb6ed4b042dbfb50824162e9750ac157507180047b064ac1afb73337f83a641a04fe1bd329fb5ac114fa92a7b2ff5ac1071a0e80047713c0738c18f906e8c1be30649c1af70668c19f95f900d6545051e1142a3be1d5e02e83a610e01098430805bb950d842c1063b4ff8b752d61b0418aebad754a041be9011c10901c3206188ec002950c814283b406f9d0a41c3dba4d62b04046d06f8dcdcee83a614e010985308054dd842816e406290fd6e8b586c1011a0806300dba730518dbfc3d1bdc1973070a4fac1cb3063a41b737f306ecd7a55fdcec18f7071dc1961067a418ed0f5477070dc1fc2aceb06071a41c63071842bd6c20e9d4a813ae5b50a95ab0f6070b818f053f12653d0f736a6bec8eda5a07fb590a413fea53d62b04fdc1bb901bc8196e07090f981cae063901b6e7ee0f05e457a73609d472070c81e829849c193c06790e9818760ad47946b13147e5390ee379069a16f004616f1065b41c233e57e9072ac1d30070fcf982b040639c53b6071bc18e5062f5600db973043d802ea5c4101bb97815d9cc81c3c069c15802a4e88196a07080f89f98f8c1bfc063b81abc) (cond (Nat.blt j 23) 0x10639818ea061a1ce550a81074a41cef6f20c7643804015085c12e2067c4f3f121eec19ef7bf4af071cf2a7b56c183ca62a07fb548641278ca6d54b072bb65a81964d52b044b405240c87308040321cc81739510a043fb1ce01c76ed5b071fb65a812fc23d009d4f95ebd3bc0060194f1fdba8429054f81ceb06195ce150a81d954219040067a36e9cca4106ecd3901d3b07487729cca416a900dba930403b6a541068901ce07ea06780026150c15787e573a952a0402ea1c0106ed54d0032a1c01341bb2dbaf98b06ebb66281dba8549041aab062cc3fae9e01441cec0094217076e148641068b1db2e16816e15c3b1d8e0100eca740403b21d01086c52ddbb460019f5072c4025484c10679831950e01066cd3171bae1681fd9521907aff662810019ef072ac19afba8d95b042a150e0173a852a04021484c1dba82190443adc6ed95a058f2a0a812004b70679d5b419f97adfed9219046e87ba5d94b041c2b7a1a53d92b04031d8c81c6eda5a043fb18e0100189ce950a810709e61508641ba4d92b041c7b012b0dac337f07080eddbb404ab06d9c1cf16a1065edab81a6b6ed36a00a8632041bfe6eb3b547937decbfd9b04dbc06301a306480df80737066cc1c6942b060bc1c650670073217042876e9cc64116a7833e90f037206417498cb73a04e9004a3066bc1c65427060ac1c61121 (cond (Nat.blt j 24) 0x128ecc1d3e078a01aac075a01b340ca752804029d9441061c01a6a078a01b7206db819a25fa061b01c3e63b7300ef06600a8432041b3946c073c4ff9b7214a40619419bd0bc7327ba0e53f806ea41cfd62a541a06e93646c10bb985410906153646c14be76ed85a041cfe56e56d0108c18b906dbc1b6b0629ee9f652c1070d81c68728729015c41d6f724068c41e62381e2106dbd2d57b01af7066a41a61eca765905ee01df47765b400ca8740418a946253b060cdddb2bb61e81766568062d01b62001af3075ac19a5069bd0cc3fb29a010feca3807729d964177006bd018a406de9ea72b550e81ca6d95b04036551c106cfc18ad7a700a763405ea14e54d9af80060dc1c290758dbe01a25078d82a5d0a01077d01b62068d10dd06fadba841906ea3552c106ce818a837907490206dc00077bc1833070958881a314343a5065c418a70746f4441a71074b4b98bd81a637a00a95438042d41b207a03e50e7632805b9dd8ddb2a168176eb95a05dbb65681071070feb9419058a15068127652a274328410a040068f801950c010699c1d236ea1c1a27075841841881bf30600085432041e84060a01941bfa2bb0796c1d832a10e01a8cb95a0509c2b0fe80076f54cc1a23741bef520074f5e6e67685ac73a962a0419f24615ac069881cfe00dba950402ea54c15b0dba9529056d3f6ea56412ff 0x155130ad9fed181d8defc1c770ca0649402550d8106fa04cc1a326fd07977b0a61324ad06e001c7d2e507895ebc1b3f0065210041aa8076d9f9deec1e66679496943c03bd9f01aac07198d801ba006ec01de2500372a1c1067bdf9044aa06b099dd2cd18019e767a66706decfd8da16a0fe4012e2e6fd94109059e819e567800fe032a14a0107a0e7001dbc077f9ea01aa6071801db007a84e881e6406ec01aa2071d8025504415a05a14a667112906ce4194bb5290bac1f41e41bc0181c742bc077f1e981e3e671076b81b36067a1ecdefdfc827b47b606b06ce818ea5a35a072801e941a7f06dbd1b92884983b298e017b17f006cd019e663706a881c3c072c01c6a555ee9b2e1681629db85419058dc1bba063d83c0e892841e44880071bcadc1db5077dde841a77078e41df9071a41da94ef7a373f0ed952806e1b656c106e7b006506b26e741b6907197b2fe62c16240169cb90aac1bb1066ddf9818f12b0573074adfa005a6071a8036ea0c1077c5dec1e33666077cc1c63069e41c3300dba9104187a06ca9ecc1e3f3bb075981da24e85ff00da94304c843b650e015f92ad2bd00a9432051f49981d2b073e4ca99468100a8322051ad2a8389ce1f801baf0f50748c38d091c9c186b832910b043a8ff472094e7015f41d7b06c8c19b5730068f41e6e681e2d06dec1e6c34329d0e01))) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x41db1523071e4fc5fdcbccbe01d732f5021ea58e813eb5da901ca9067d4fa81dad3ed001e7a06b901825079f81dee072f01c7a3a300ba861041ab906a8c1b7306a95ff8ba99b83b2e1e013e8001e77077ac1b7306895fc41c7306addff0193506af41abf06b841822064cd0901daf5316761c3fb2de0137f06a801b7006ba0df0032e54c133d2e666a064d51b81cab0ed9638041bf80ea732804decdca9fb21a810179c1c6d06ac41981abb071d4dbc1baf06adc1ae9064b56d022e216006dad2f4fd019314e34bc3f57f4470578067dcfe10acfe52e81c7d3fd001b6c067f99bc192e06ae81c7433306ad81ae806e9818284a56624bb4b9064c01bf406fc0ef99c4ce01ca807298ce8f8018e83666654704aa001e3b7bb06ad56c81de306dac19fd66e0799dfd0192d06ae41c7306efc1bbd067b402e5914118406c981ba45528d9801c7c4b7b86d94b051d41b67330fdb9519051b018744a6072880076fc1e377b706ad41c6f07aa90c019e907ae80250c54107989fbc547206d9119807e50ea76280418f806fb9fa5eaa9fb65681001dba067901bb4078c9ec81ab0071a81b62067d01eab078f8eb01e6e06ee9fac1e22073b81c74071c81a920604617647e7070064984d41a3467c77d134001e277b1079a41c7f67c077941aaf071a41db907aa8eac1e6d06ee41aab7be7ea3f2075f41bb3 0x10709c1975060ac3941b290738c1b7f065ec329d8e01060e19165072e9398e841f25078994c819f8077d8edc1bfc06ee81a6c065f01869060dd4a58801861061d81a0fc8cbc1a207bc47aba86219051811e8dcd79323ae5a81b95ed4b04063007bfc8981e2e073a018a240182606189ec81ea406cf01b2a1aa065c0196606588032a6041078fc1b2f077c41bff06ff41bf906dd41c37070ac1e6606f8403299141064e0193a065d848d4a81e7e072f1ef4eb36e7e92c17bded9fa4b06597692c112e153ac3fb1d6014ec0c8652805d7218a817b9077c80079edea447b8077c41b350ec875805ed13bae1f692c1003b194a017aeecfdb6a05cf006210799c1cb7072e41cbd074cc1dff07bc07dc1eb306ffc1eaf06e9c1aed068e42bc20739419db88cb41f1eddaa9f068a42942a42d44ec1d7907a13a67d13906f851e81994b0591ee85941c31001eaa060d5ecd9e50063c9a80bed9fc007aa41dfd060b82e1cca01008732405ea8bec1ea1076ec21770dfcc183206e8c4001ca2071e01ae6060b807ff1757f1017e81a32062a81d7a072c802ea1dc172a651a045c802ea600172f7ed0729c1ca5060e418b16703676713ef001ea05f6077d01af8060e01ae61d78c1e7c52706df01a2e060adea41d4193c06aa81b7acb9ed5b0402ea58c13e76734e036400a963204a0759c206088bc18a41abd) (cond (Nat.blt j 28) 0x41d33072841ce70659c1eff061d019b74f4062c59901c31062cdfa43f1987a55042410b854380439f2e3a56c16ea001e6b07cf16c59d9e2ee070fc19ad0618c1bf306a9419b5202a81b61073ec1f280669c19b74fd061cd3fc18711e6073cc256506fc41a755393e14f0438469077ac1e293a2069c4007bd99b1d079a81f3b5b06752ed070f819ac061881bf206a9019a6061c81870071073c81b60073e93f019b64fe1e53b907cf401d9098143900975430419b21429c1ce007d8c329cca0117a4ec46252907cc82a81a715244b806fb55d14ad3b429432190e01ba86419040079901f355aa66f5cb9c1c3806698183c06ce81cf406ec019ac083d8d4cf993e01c703e5066c000798c1f345a966e58b981c3706694183b06ce41cf306ebc19ab06cdc1cf106c843fb25e0106fa81a7c0619d4a803fb2901201c7300b95410418a11018680628818310fd06fb018a40fea638058d1ee418fddb5410904063f06ccc1ced4f1a76c95b054cf257b52c1061a8187f5ee33846a0019a4065d819a600b9544041861071a4fad0cd4cc063a078e01f2957e6632caec1c2c065e8183006f801a72066881b2e073a01f2b078b14e0025908c106e8c197f3b70e9193afee9d9641060f0fa003f6e981703f6a1e011674f60819a0071901c601af42e37306fd93b13cd3c4007afd8d41e3307c915e58f862b6 (cond (Nat.blt j 29) 0x41ae506de41ba107ceca8c1f3f072ac02e1d1415094a86b806d884941e684ac3e106ac01c3053e062c818ec00b7641041c6b0669402e18c810ecb638040241ea65ec07dddac41e4ca41c7a067a0187e07cd01bb8079d01c60061ec1c2e06b801b7427e07ce81ca6538067b819e2072881ca0071f01cb8066da9dae52c1067cc1d695200c480197f0ecb768053001f3106ed41e71070f432e10e011bcdb8f94b041d750d3f4186f061d31d7652c136d36e004993f04c14fc06a0079f81f6f5e46a9071321071c819e0061d81f2c06ec01e6c070e01c2606ae01b6c074c018a327607cc81c7e073d9b501cb0a95b94b052dc18be065c4196f5310758c1d6107c94036ea04172767d0eda76804d071d41c71071cc18a80bb24b062f419e94f62329ba56c112c00ca7600531210ca7608053da9ee10e81a7d843a069d6e52c106adc196f6714ef7eb4f44f54f74f6001e7407d956e99fc19cbdc1c68066d8186c44a4ae065981d38181c6e072994a01cec06ff01aae07bf1bfc2d01c6c00e9545043062d419e14ee069f41878062d09ac1f27071cc1f3012912a079fc3a4196d76b843a041d684e0475001e71061a41bf906aac187906ff41969061d96dc1bb5070cc18b5061ac4b9bbd99867eb76b854a043f40079bc1f605b567a0622f20718c19b10619c1bf706aa4c152a548c187706fec1961 0x15f132d431065cd2fc1e693e10ecba4d51b04f892dd2d2eb658e81628079a4007eb41ebc6226e72b407dc01cbc0af33f072c019fe062d01bb2095c081c64714be06607188fcd2e81ae2079e802d607aec1fac6216e60ae33e072bc19fd062cc1c6306bd41f690638018e3063f43e9d8e011770719819f6063f9abc1cec071a8025504c1060cc18a71276aba7fd95a04007adc1fa85fd6e20aa33a072ac19f9062bc1bad56b0c246c0ec06ed419bd0688c1ce701ae02a41eb607e9d7f1b84ce41caa067e018ae062f02f41bac075995a90946072c1907d990c16d05068881dd0dda9045760ec57d42201adc2a01eb507e997edb80ce01ca9067dc18ad062ec2f01bab075955a50905072bd806dd41f6542b4674e6101a2187b543a050d5a8bfb2d52415730e957a3ff01ad02941eb207e8d7e1af4cd41ca6067d018aa062e02e55982072b1506ea01d62070e81aec07d881ce4072f81e50d0fc41d6a5720e84ee57900c501eb107e897ddaf0290cd01ca5067cc18a9070e41aeb067ec1ba7075841f614313e61c19ab1959418b7420b95d94b042dc19fc072f08ac1c7272e0d2b01b78009632305cc14801c350f053b56656f075c55d400b5066a01d720e30eedb8f54b0509dce15b55d95d00062d018ee067a019bc071b818b9075c1ca8498018e07aac1f7c5f16b607e32e071fc19ed0628c1c33)))) (cond (Nat.blt j 35) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x10669d48ad8b546c152203faa19641eafdc8a05ea92cc0720079c96c91c3f55086414fccb9fd5b04beafcb8a04007e99b6fc079b819201215eb06d996b81bf0076a81c2c07ba12841ab407af83aa1ce015eb06fb41da706edc1bb906ff41ca1064c0f07bcc1fbb5ed52a7270cb97480418bf06ae81be04ea007430204193f06acd7b41eeb5f11b052bdb96329052bd0f41e34eafdb8a068f258a81a3cb92a043fa9ce01b92d41b06e4b546c14ef4f0062c87c8900b9513057b7fb2d46415ee0ad5ef5ed739642a0539f25bb52c143e67f063ec031bb41fad5bf07fa08078fc7071cc1bef06f841bbd063c55fe9dae96c106c90192e075e83c57850e53c96ed6f01a26723101fa54bd071c17897dd7f16fd3c5781792e58c86415e400964300579579979d7a17a4006ef41d7706e9c1d6f5e000b9732041c6c078e12cd7a14d0019a9018bd063e41c6906f841d6306bedbf83b5ef8d9819fd00507e996e1ca56d03ac1df8073984062f018f807cc01be026007bdaa5cc86416fc3645bc067edef01e39065ef698c8641075c8196a0020e8061d81ba3066d57c9d8d2d0007db1b881fb307b801eb41418f10e50e66f8061bcf801ab207d981f640e707a80197223c07a903a199818b8075c81e62063dc1cfc071a01ba2066d019b2065f1cecef81b3476276676773c3bd06ba9d8590a546c13e00e3 0x1007653206a5d4ca41061d8ffdba41e69067ef6994ca41077c819ea001dc1f3d07d941eb5720141939065d418e507ebc1c6f076fc187b06f941f251696e7068dc1e6f079841fab3ad00c875404321d4a0106bb4eab6e9d4a413ee3a301cfc1fe907ac5cd01cc1f3707cec1fff07fb41feb065d01c6f070cc19635f106fdc1f2b077b41e7d077945913901bfd62f06506bdc1f2134025d8dc163507706fc81ce2381c3a62f07ab8197506d901b38069e12d85a8025884c1629541a0552354ac073b01ce806fc81a3ea3b542a041920a3b942a041c2007a901e64066801ab21f034600976470402590d4106be0f761429510a06dd354ac12b807ca01d8073524a525063d01ba5437510a054cd4c8007ef5ccc1ea55e50709c1de10718c1eff4b806bac1ef5064dc4e19623622076e41e7172806fac196807f8419c28310873108041f2a07cb81ff207fac1b7c5c1be6072d8032e5541070b41ce106cdc8c41ce7739541a060e550a81201be5063d01bf5079e41e39065d41aa76231e6079ae8f2dca81141af087b964a06a2e592814fc063ac1aaa06df03b2dd201078ec4dd4a94a4007ed1ca81e7c5bc06ff81db8070e81ef64af06b881eec072b81b30a3c862a041fb7064b41e67a3b862a041bbe06ee8193d06ef04b401d90c014fa4f706b841ef906783b642a047068b28f2d8a810d2) (cond (Nat.blt j 33) 0x10a5061841ba31212af065841faf32c07ce4cd40874a52b061ea5928107ec03f800a19def43f01ec18201e2070fc1e6720197006abcac01ff6066881ca306ab4ab419f2060d8ab0abc1b7507dfd5d0b842843c428bb0ac339068bc1e69dc96219041c7c6eb061842b41af62e8feda95904196f0a1edab4032e59810cb9648041a6b06decae0ab99c8a9cae8c9018a0068e57b64d92b054a298f64ac13bf07cad2dc00f57b60ea0a2d01fb80747f91bb0a533207ae01bc021d4dc1085310804021d4d41070d41fec065e01a2507ebc28736a5066a419e5064d4282707ff41c3f32d073841cb106a9c1fe3072cde940321cd010fc873804abcac01f7b063a41d2f53b0c8310804282207c901a6600754300589c1e3d063d10b8031d9501983a42b0660e906c1072f81f7e467a654219041f3d07d0606a2973a10b054068c81fbc0ed873804b87b965a061f65968157e9948641db9fa6b07b67e9ac166c2a5c7eda6a05883fb690241feda1090418b4953da1b0418e302a594ca41a9654190432194e010cb6538041d504201067e323f69a81062cff6904241002d9ddff69952413698f50ac1ecfda9a045b1ce594a81063fbfb508641273965ba4b06d97b52c1c7eb96a0723fada81ebfda9a04007f9019f2db965490769948641839652a04007fd0193e065e81fb2071d0b881f7807ca8321d4e01 (cond (Nat.blt j 34) 0x101106ac019ee073a81ea4074a01fe4dc95219041abf7e9073ac1ea557c06b9cb081f350a28c1daf0739c1e6d6e87e873b33707fbc1ab70688003c1aae067b01d2607f881ce60a2d0287c6b507b982820522523072f01cba066edfa090df8c03b66101079ac1b5f981ab933501fd0d06ab019ea074901fe01ccc41eea4b906ba828b40678c1f68067dccfc1a2dba6d92b041ab7067e81a3407ecc1ac19f0068c81ba90769c1d6f07dae92dd8a81bad854a0419aa07effb63e56c1f9542190400a1e04b5fb8706a9819e40a1d01ebe4fa072d002e1cc81066c828ad6bf073f418a3072f41a22066f01f61067c01ba50095325041b7e07d9037b95e3068981bae067c81b26009543505edc1a2a068b0007cb1aedcb81ca207f8a8edd8a810028721277e80a2a1ae83f028e607f902dc298182b1ed071a8d902821079c81efa066b53065ec19fd073e01ca806ae81ab8072b81ab62f42b8061841fb46f7061a8ae8aec186d3b6e9486412b606e9c1b7f06c842e01fa957e0ab2ebdba921904a1f22bf5360d1fa98f54ac107bec1a7506da4b90ae8b9818c00a1b848df901cf407ec0af69cf54ac11e8065d81ab52b506dec1fa5067e0183c2b22ef241863075a41f374e33eb11188f9d0f11d01b370c183d0668d786e8b546c152106ff819fc07ce800a1ac481f8419f6065d0183a2b02b306de41fa3 0x100b9742041bf46243c8068069a41ce8074c04a01b6e06fd81a3a005c8183306c06bac1a290749c1ee1073c4e16c6c759890282b070ad806fac19f707fbc1c370a3c428b96f2067073e41a790758c1fff0a2dccb73d61b0477bd32b06bb03fa1ce0110b9c03fb2101a3c872a041aa700182e16d0670a2c9606b981a24074881ebc073b0973b952a041d3d07fe6dcf54ac132523813306fb17f1ced94a81cb6ed5b041be273b762a05af02a1cc601fdb731905b073b5bbdfe41aed105cc1d7506cdc1a2d01f381bbe067a81fe2441f6406af819fc073e81eb4073901d3607fc828aa07dd8c07ff81a32068f9e6ba241c2a141cec11bb9fe01aec57efecb659041dbb17112c06cd41be5068ad7d41ba587cb64a0400608c28e17028a96e206aec19f9381f6107dcc907fecb06eec19e707efc1a2f181c27a3b872a041ce8069a01e3c06fe870065100059072e4032dcc813212b6a3c762a043c8c857f97f4019706ad819f4073c81eac072f01da40688428a26ed07689bd0182a12500651020419e206ef429d842011240709819bc068881b3606ca9bc5a941a29004e860a2ed4067a81ab3067c41d2100a6530041f700a2801eea07bc1bb1be99997957ec0101f37481ab1067bc28a5074a41fe5076c41ced07a9c1ce90a2e55f81ae9066f8d07da427e6068c81a20067c5cf41ab907fc41a22))) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x106dbdbe003b2dd013e701c07040e7c18095c1b01b81fef2e00758c6999801e3d06b941f23077fc1c270748c3b2d9201dc86219041b6d0ec864804fa8187b002069062a418a8005188ac015932a1ae56c100507d940141f6600507d9c015d3b80056c1b69005681b70007641b7100874eec01dc4c29c01936d884015a6300042c1e320060d8da9521904018286300a076e002cf074c402cc2f100d06da40301da200b077dc02828fc0090a3f4030286600b0a1b4028296a00d07bdc0341ef800d07be40301a6b00b068f402c6941c2c00a1a40087323040206881e210071a106ff80186801d7900517f075e80105f81d7b00317d075f00085f01d7d0028e617b0750a38028b606bd1cac1a32069c41d3006406fd019ff181ff00d7bc1cc1cf0077b01e780704002e54801131074dc1bb906dd58ac1a6112f06ff400a3905e41881cc1af2068c01d2e07ba01a6f0a3e028e06f9541b8e074801aa018300ca83704bbc1fa1073f4182b72157e5b80a106dcc1bfb068fc00a3885dc1838101c428bc06006bc01a2e074b01ee6073d8607da0506fe18a1317131b6290a0c1c9cce01bf0067f01ff4070f01b01d683828b2067ec02a5898107fac1ff9074a41a6c2458c1afd06ba45997b95f58d4588ec96ed5b0534fc076906881a3c06d9800a2fc5d01b828b9741aed068ac1d2907b8c1cf30c1f65 0x69ee5528100bc41d28005928f2e0a8100bb9cf2a0a8100bb1cf2d8a81004f8a8c013d1ac004f28f2d4a81004ea8f214a81004b04e28f1d4a81004d86ec0135a3b852a04013312706ea4012607484012d13106ed80130a3b842a0402ba73b842a04012c23f00add2f402b64e900ad44ed1f400f2b82d91b0400fdb52d91b0400efa82b91b0400ff06cbc0120065bbfb6196410049c196cfed942904012607a8000f707b9400e7065a19b000ea0659d2c800e907bd800e2db862190400ed0658d0f000ec121fe952190400ff0ea4a0003f83a41b78002e83a372148641003982e51cc0064ec7a800f5fd942190400f30eedc942190400e44a90019357b4003ddb9c00b37f3002ccd9400f20ed98480400af0ec87480400ae0698c00a60ca86480400af0eb95480400ad068f400b20fe76380400b043e002bc1afc002b83a9d8e01002b0bb800b943e002e01b3e002dc1afb002a039d8c2010029829d8c201002c819508201002b01d0c4201002e01921001d10bc007406bb0007400ea8740400723a2001b0036e15410029c02dd94c1002957e4007600c974204006800c874204006000a864204007d00a654404006000ba83304006b06abc0078006543204007300dc92304007300ba9230405c02ea08c1001d803654941001d0036548c1001b8036508410170095103040062581a5a07fc41ab8) (cond (Nat.blt j 38) 0x10e30f612c502d555776f607012700a07cf829fe075901f7e06d13016b12a0a5f81baa0a688611d073a01d22081c724bd06c127073a82ac2968071ac4b43d48f08e8180007cf429fd075852fcf9c2abf3e90aa0ad073a4498ee03843d04ac4c42c41ce5842910b041d260f40a00b60019c4d41aa3124079a41e73069071bd2f428c1dc2cc3cc19418a412100fec74040144944d85981f390a7e41d3f4121334781220670c4a03c08dced1c11bc1db215281120003381f370a7dc1d3d4bc4770a4fc3a01b41f42bbb23e56c12340029630a2f43b83c02882901a82f0d1620ff141cbf073841ce31730fe176eafdc7a041d7a3e0070981f343af0a7d02e03ac4882a29bb2d681a6ed95a041cfc0b70028b90660a1cc2f8d0ef07da430708c1bb81710a743080400a2dc1904f03e44a82f0c3bb0a1c4b0ea0a4f41f2f074d429ef07dcd48c3903f429a9bb21681b85c94b042f01e003371b24e100cd85e85bc6ac5d86c558401b646f006d41c39006d3b2be62c1005c06c949001b20678801b1eafd98a0401af066ec01ae0638001ad16a4ff0019eb1fc0059f6e3e56c1005e9ff401a1c76e95b04017fa76e75b04017d4a800581494017313e439005e81829005e41be6005e01ca2005dc584e800176072a001606ec005d04fc1a7a005cd3c4013d172061a80134060c0013b134a8b954a040139 (cond (Nat.blt j 39) 0x4008296a00b11007338f282f02dc29e50a4ad6a01f36550c641076b02f45ac5a57a803fae541064dc4c02945994f41fe35666740ab5c1ebf5720a38448438c0085e80081fbb0041620061bb00612a00706b07e00613a00507e0051b20041b3003127002127010385c03fc6a860a5539077a0297a085e82b41ca50a3f000633c50a453807ed4d06e0a616306ff8307ae41ff7077d42e829bb4f9072ad3d82943d8386eb6192810a68000612c1d03ec1daf0a406607eb41dbd075a429710cb4308042883884f41d2001f241c83e468c5ac3e8b0a9f829ad0a5b44f01daf173074842cc3071941bfa076e419029730f107ad6d8b646c11ae12a01d0a5ac5d02aed0a6ac2b070700f7076ac6943d05f091730a60a3d41c7e0a5cc1de3660102a2b5b10a6d402a10c01079e210e442c11049c0685c028c28f2071ec29701750a7a029681710aba8406d0ef074c82a770a6a83805cc29a80a9181ff407fd8fc16f029fc4c02988441125ba2d91b0400c1dc32e1920107ea01c3c52b07f07e0a6a028ee0fb0bf07501507da41d6f0a8a4612316200ecb85044c01ec1f16b05983ec1f82fc99b6d508641ecbf95b05db2d528101007d902a24143943dc18c1b81804a84d0ae7fd95a044bc1ac1e003fa9d010a68028e67c1b570ea854804394007d802a200c1d42a700a5f828e41296c1ac1b9daa15281 0x100a10216700d081f2000e6c2b800830fe0037038000cf53c0021730027c2917f000c5f000d806d0037924000c1ff20021e1002301ca4011693141f58181fb1076dc2a7107fd458d6945fc4a038d3c57d45885ad4cc40f700a252101f1741914029d9181070d83a06e01faf0e14ef0a9bd7cc58058568c5a54c44983d7217b52c1002153b000940ac0021a80041760031b6))))))

theorem ok : empty (outer blk 40 700 41 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 40 700 41 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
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
        exists_eq_left, v3038]
      cases h 11 13 14 <;> cases h 0 1 2 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 11 13 14 <;> cases h 0 1 2 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748]
      cases h 10 11 12 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,false)],[(3038,true)],[(18,true)],[(2748,false)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x10058031c84201004f82dc84201004f021c84201004e82d884201004e01d884201004d82d484201004d025484201004c821484201004c01d484201004b819484201004b025084201004a821084201004a01d084201004981908420100490150842010048830c84201004802cc84201003f828c84201003f024c84201003e820c84201003e01cc84201003d818c84201003d014c8420100500fedc40405003fb6d0101b4803b72d41001a1900dcba50400665c0372e8c100c00edb960402803b6e50101100dcb970403c0372e54101c00cba9304000000bf0403b6e10100800dcb8704054032ea14100400dcb77040000009f040372dd41001d402e61d41001cc02e61cc1001c402e61c41001bc02a61d41001b402a61cc1001ac02a61c4100000037c100cba650404402a6194100f00a98630403c02e5d941001cc0321d941001c402e1d941001bc02e1d8c1001b402e1d841001ac02a1d841001a560098765040067500261d8c10120098757040400261d54100e00987530407c021d954101d0087653040200261d1c100600987450405c021d90c100000007c1009873504048021d88c101700a4325040540210c84101300743230404401d0c84100f0064323040340150c8c100b0054321040000000f04021d84c1006004321504010010c84c10000002bc1004320704000000cf0400c84081 0x10089a618c8641009cff90c8641009c7f50c8641009bfb50c8641009b76d0c8641009afe90c8641009a7a90c86410099f690c864100997e50c86410098fa50c864100987650c8641008fea50c8641008f6a10c8641008ee610c8641008e7d90c8641008df990c8641008d7590c8641008ce990c8641008c7d50c8641008bf950c8641008b7550c8641008ae550c8641008a5950c8641006985df72ea4241006905d772e98241006d2a61902410079ea61cc241005bf72d4c241007d878e61d88241007eff50c8241007e7690c8241007df990c8241004b772984241004a43fb72601004e03fb6e601004943fb72201004d03fb6e201004843b726201004c03b6e6201003f43fb71e01004b03fb6de01004a83b6e5e01003dc3b721e01004983b6e1e01004903fb6da01004883b6dda01004803fb6d601003f83b6e5601003ac3b721601003e83b6e1601003e03b6dd601003d83b6d9601003d03fb6d201003c83b6e5201003c03b6e1201003b83b6dd201003b03b6d5201003a83fb6ce01002dc3b724e01003983b6e4e01002cc3b720e01003883b6e0e01002bc3b71ce01002f83b6dce01002f03b6d4e01002e83b6e0a01002e03b6dca01002d83b6d8a01002d03b6d4a01002843b720201002c03b6e0201005a82e484201005a02a4842010059832084201005902e0842010058826084201) (cond (Nat.blt j 3) 0x772e5524100aef72a1524100bc772dd524100d96a61d524100bb772d9524100acf7299524100caaa619524100dc0cf661d9524100db8ceea61d8e4100ce6a61d4e4100da8cde61d94e4100bb8aff72ea4a4100bb0af772e98a4100aef72e18a4100d88cbf661d8a4100d80cb6a61d8a4100caea61d4a4100cf0ca661d94a41009e772a10a4100c96a61d0a4100bbaa6190a4100cd0c8661d90a4100ae0aa772e8ca4100a9f72e4ca4100beea61cca4100cb0be661d8ca4100cc7fb50ca4100cbfb690ca4100cb7b650ca4100caea5d0ca4100ca4bbe61d0ca4100c9fb590ca4100c97e990ca4100c8fa990ca4100c876990ca4100bfea590ca4100bf4aba6190ca4100bef6d50ca4100be76550ca4100bdea550ca4100bd66150ca4100bcfd950ca4100bc79950ca4100bbf5950ca4100bb69950ca41009a88ef72ea4641009a08e772e98641008df72e1864100af8aaf661d864100af0aa6a61d864100ae8a9e61d94641008f88bf72e90641008b772e50641007cf72a10641009fea61d0641007bf729906410099aa619064100ab09e661d90641009de61d50641008b87ff72e886410079772a08641007ef72dc8641009bea61c8641007df72d88641006f772988641008d2a6188641009e899e61d886410099661d48641007b772d086410098661d08641007a772cc8641008f661cc8641 (cond (Nat.blt j 4) 0x404b1432da1b0404af432d91b0404ad432d61b0404ab432a91b0404a9432a61b04046d987a41b04046b872951b040434862951b0404a1432951b040465872941b04042e862941b04047b432761b040479432651b04043d987a40b040475432a10b04047698a210a040471432910b040472539210a040470439210a04046e738210a04046c538210a04046a438210a040468537210a040466437210a040461432610b040462436210a04043d432510b04043e435210a0403b8fecba990403b6fecba690403b43a5fdcba690403b23a3dcba9690403b03a1dcba8690403ae37fdcba7690403e0fed97690403be37bdcb9769040422379dcb8769040420fda87690403feeda87690403fc3e9fd987690403fa3e7ed987690403f83e5ec987690403f63e3dc987690403f43e1db987690403f23bfcb987690403f03bdfa987690403ee3bbea987690403ec3b9da987690403ea3b7ca987690403e83b5ba9876904036c33ddcba95904036a33bdcba659040339dcb86590402ffdca8659040335dcb76590402fbdca76590403badc876590403b8db876590403b6da876590403b43a1f9876590403b237fe9876590403b037dd987659040334fecba49040332323dcba949040330321dcba6490402ffdcb96490402fddcb86490403a4371d9876490403a236fa9876490403262f7dcba5490402f5 0x1014df2e7596c1014d72df596c1014cf2f6a5681014c72f6a1681014bf2f661681014b72f69d681014af2f65d681014a72f61d6810149f2f699681014972f659681016b21dae96c1016aa1dae56c1015d661ea56c10169a1daa56c1015c661e996c1016895be1da616c10149b2ebb52c1013d72e7692c1013cf2e3692c10159e61f692c1013bf2db692c1013b72d7692c1013e93af2eb652c1013a72e3652c10139f2db652c1015ba1db652c10138f2d7652c1013c13872eb592c1012ff2df592c1014ce61f592c1012ef2d7592c1012872a3552c1012df2f6a5281012d72f661281012cf2f699281012c72f6552810149661e992c1014d948e1da552c1012af2e350ec1012a72d750ec10129f2f660e81012972f650e810128f2f590e81012872f550e81013d661e98ec1013ce61e94ec1013c661e90ec1014893be1da50ec1013b61d650ec1013ae1e590e81013a61e550e81013e9da150e81011bf2e768ac1011f11b72eb58ac1011af2f660a81013e610ed8ac1013dd0edd8a81013d50ee14a81012e661e98ac1013c650e98ac1013be10e98ac1013b550e98ac1012c661e90ac1013a550e5cac1013812b61da54ac1012ae1ce54ac1011d218e54ac10138610e54ac1012e12961da50ac10128e1ce50ac1011b218e50ac1011fe1e594a81011f61e550a81012d50e1d4a81012cd50dd8ac1))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x4488036551c1017f03fb2de010fecb68043fb69e010feda88043fb6a6012f3000003f04000013c13a132d3272ff5b90fed98805c00ba874042ea1ca010ba87380440ba7628050f87e16a0500b6524043cc037a5b23fca76d95b07b65486411f61f45e600b7624049855fc2dd90e0123a17ca76d94b07b6504241ed954190419504201018cbb2ff6ac1018c32ffb6a81018bb2ebfa6c1017f772fea6c1018ab2ebb66c1018a17e72eb726c1018997df2eb662c1017d72f6a6281017ab27b6de81017a199e63b6de810199663b69e81017f17b72eb65ec1017af2f6a1e81018b3a5ff5ac1018ab25ff5ac1018a365fe9ac1017cb2ebb5ac10189325fb5ac10188ae5fb5ac10199b21fb5ac1019918c661fb5ac1017f365fa9ac10198361fa9ac1018fb21fa9ac1016ab23b6da81016a18ea1fb6da81018e21fb2da81018da1fb69a81018d21fb29a81018ca1fb65a81018c21fb25a81016972e769ac10168f2e369ac1016872df69ac10178b25f69ac101782e5f69ac10189321f69ac10188ae1f69ac1018817b661f69ac1015d72e365ac1015cf2df65ac1015c72f6a1a81017e179661f29ac1017da1f2e5a81017d178661ee9ac1017c96fe61e9dac10159f2e7696c1015972e3696c10158f2df696c1015c15872eb656c1014ff2e3656c1014f72df656c1014ef2db656c1015a14e72eb596c1 (cond (Nat.blt j 7) 0x41a41a92d8fc0e988c872fe53a06406d2640b726223a06ea983219055954a43809948f459c036991c10b8320807b6990241466327640a049a418406a40fecb58042a1bacdb46c50ad8f52bce28184da42a418d5fcdd568da859d41bacf260a8123a16afda654907f69886411e427c56cf298a8138f00b8724042e14c20162b537610a0660a986c1575001fd9e9836057836e5c03b6a5410a60fda978043f6a62013fd3bb13f6e1000005f058c3b699524106233f1b90fda848043f6a16010b875380402e1d5010b87548049c0ab02e610e010b854380661298ac16351d9ae14e98ac1537642a042e614e01da6421906616992c1004bcead1c4aeca1f71b53909cc9d9068122a0b873280400696640fecb8804ca41a41a83fb2d2010fecb38043fb2ca0156056832e2341f81ea51206b46c3a600a984504a4ef2b34b51f90b874380403b651411ed4bd4f91f107400b8326043e97a803699141eda64190660a906c1eda4109041d90420100ef97c18b98a260e98ac10fb69886410f200eec2dd88201068eda6209057943d51decf21ca810000001fc117033000bec1d59d42ea1d6010fda8780565c021d9441334eda8659042ea18e010ba864804fe5e3bb1b95f31988d7e48efb6508641c76d94b045f6cf1d8a8100b6424051c56ec047c4e60b76328041950c2010b65438046f4797b650c241 0x5b80df0188181b007643605b701983f8dc4cc7b6544241076320804ed4043a16a0f41307ab4ae6e65720ba7528044c44c081341320ba7638042e9d92013274bb2e52b11346fb5ad5e3221a75d94b042dd50e010049de9d7f90b03f2e1e014214331630ed12b4a76bf0670ee13f261127623625383f2dda0116e703c8032dcd410fcb308043f2cca010f100b73020402dcc8814e737956d3272ff12ceda821905bc04a52a0a998eea0a816bf643b87dc9ac2d950a010b642080661508241e9542190419018404261360e045df43f91e9ac8384fc10a93f2ddb656c11222fb2f72f561b9da9cd8c2e190e01182a550e0186a954a056aadf6a1a81da8e54b04000d9545044812a048440ff14ce061c0277b76d94b043f92983fcc99506810fc0b8632804cd21aa50e810ba86280403f71270b10ba874805db5d9d1a9a894b8890fd1da4fa04c82d82dc2e12c03d53e91c89c1aa822c2c84191e8a91ae95a95c882402c3f2d8a010fcb6380402dd888100b763204ba51d7fa5086416b4da8e94b055ac2ea10e01016f5ad41d42f02ec1cc2e9c303803843fdd81cf9184fb4facefc7ec29d9e43f44a54942b76bfa62810ad0ae4a60eb4f04682666a009c002c9abda94b9cafecf1d4a810ad0e7fe95219071d7652c12281b2da8e95b042dd506010b64108042ea1520198541090400af6aa0683700b0)) (cond (Nat.blt j 9) 0x12e126f26726300a6545042b83f2dce0106d26300b873204e0b8652805cee18a8136876677e62aa965219058fedf6596810b964380765ba92c1011b41e949dce57ad1eda85aa5ad43f2d4a010fcb538041acc26d76a52816c726223a0a206200cb855048dedf66168175b862a0402e14881a98521905ce406ac464b5d983a059cd1a43f2e620106f47017e0614be00b953206d7660a814fa72c4b857e7b80fd43667467c0fe13f2b613e953a62b04dbdda421d4ca01b5d943a04f8c4cc1997bedd750ec100b7522065d698ac1290c9300b985006e365d681b85d43b0661698ac1d97e64b04214c820172663e527641a0656990e8112b013adbf44c0cfd2a4398499bc4bcc4ac4a84a44b44b00750f85b13a9bf10f12a15b99919b19e002a6154100da952043faa5601b7da95a06e36a568100d9850043f2dd6010fcb858043fb616011f73ff126335125b5d872a042edcc1b98eb04803ecba361fa92c10fefea410904480052d5292610c04bc6ee0bf21cb1ca93b055365283702780fcb548043909acfe44803f2e0e010fe00b98300400bb14fd062002e5d5011e90097543042e88272002e0025950c15383f05f23a00b95438042e5d0e0100b965404025d50411e20875438042cc9ac00726286301311320f97b15344b243e4360f846242816a6ea16e304d81a50b13b0b12e15a13b33032e720 (cond (Nat.blt j 10) 0x11e33f21a11a233a62217906c1a57a432617c0cb530805b17a01bc93a1ca82843bc183c57c4f07ae1fe4be0e10e044884af0784fc034ba1ae41fc8c894ee1ca8107701ca03b53b9bc13981fc7f02fc2f85f4f1ff2ba17e3360ec57a7ac1bf53c5385fe060e12d9bd03842e5c0a8146f82adfa9ec8c0a31369ba92c11b86770ad975a43b05c0018355fb17a17b3330e998a653a055d9ea06ec6e9f98800ba971051842e9d0e010a57ac06064695a91800854340769f992c10a5b8da75a051ddd4a986c1380694c9906c1606b53015b5dfcab46c85fdb7e317c17a01be82fd381b892e01c47b82c42c15b1df98c14a97c0182a000002f052c4a060f8183c00b7654042dd842013b91f800b8624043903f2d0e0176d52f16e10dad6ad9ec995ef54edd8a81a97532904184bc404bb69842412eb161781a804a86f00b54b66b84ae0671e40a70a6562774520060805951f9af1c2e62ea00a95450511651a62fd3b53b70b376f3d1fc3f2e0a010a700b983206e3650e811a217a7ae63636c1c2e5d4a01975a64b07b65d524117a179b8d972a045f25ca906c117a016f14e1da85f45f1ea109029d1f8b801a5dc13d9fd81941b02e5d4e012e3176532761b041a262990e810b5320805a90053376517806476b1361372ef4f113b0b87528044f419858c5c402c2914c5d8d7d44d13fdfe1a9d1f566ab6b3 0x10b26ec0770190722a31f01f13a913f5ed7ff2324615ab062add8d4e43481b4021cc8015281ff0b622b0b1001c0a847b87bce9c3d1713d5eb7fd23000eda6505d91db01d48b81f432e0ca01228b8d753a042d18a1be2dd7592c1d75e64b0432dd4e012c072c06927a0b25225e47f62290f56dff079c7a0e804d8cc93f19a104b007100a75410568d685ce54bdcf42b802dd4cc11bf537640a042e94ca01008532004032dd50107c1b1eda5309042e60ca01cbfed7a0429f2ff69681064ed7530905b9d3d769fd92c10cb98280419c6d41a1ef6e35d4a8101a26b1b81b93711275b57e71fa1949d4a5cad484182b06095ffc7e554f15870fe4fb215dcd07f10ce4cf655298ac10bc0e57fa0b9530805facd0172685b27e41f74267e07284fe060887d924d3e1dd9ff147600b6553c06d46d8db8490a23b65c86414ed07b00eda630548b2ffaa68100fea65043dc18244832d50e013152e5ca810e40bd7f219f900739409856adef47c1fec7bdc853dcb313c42bdc942e8cdc32e14a01382ec900e6ff4f523f5a97bb1ee7f91ed24a7f33fd7b75670619ddb41b81bc7a079ecf65ca811ea0701e9015958acc23d76b1b51a4fe6421904193657992c1952a61b06cf654a8101d99fb076f84ee2385a27b41e77f21e60cb9838072ffb66814e6b3d982a052ed88c187a1ae06947d17c17d74057e7b0)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x10eb77156717057d0f00ff282ac3c41f08fc3cb235d4a810619007e10e42f52c4b55f41cc2adfb58fc18712a4063f4eb55ddb8d4ac3b002a5d1c14b40601293c5a09e9cd85a5ee05bc2d45b81876064bd7f1ed16a88c43989f5cf05c94dd906810e61210d975280432dd4a010853108055dae5f50ec100ed97505f317640a0428418e0a5cc681060f005dae42854842e8bad8d4186727a4a90618c8e08e4fc56a57cc18f37ab5a17e30b985280498d7008752004021d4c8156e0b3cbfda9a043f06815dc32d4ca010fd9858044cc722226e26dda6fe4b0549d9028126f2607210cb5208049b42e5cca010f3d97e43b04a01ab53d42b8afd8a4183b26e47d060dc18e77b70f543173700874340765fd92c1b5d973a06a5cc86410873208054a838a5ca986c1974a61b06d765ca81528741a04183400291dd55ac30cb985804e981fd59000a238dad4d5a841a53a42a8acc880884ee45bd7f4182f2625bb77356977777d0eb12e063b94ec1835074443a1a7c18953d06f542bc75d43b043a4032dd581061cb7fe6b04a06400cb95406e5750ec1829530a0432e0820108389c993f110a50b40610a60a7001e8aaddbf69b992c123300fe6450449db9ded75e43b040741db2ffb568176a2a60be52e5f0060888d44859d040bb488b8d543a0403b551416e63fc76453a4c19418ac52a06f0780b7076 (cond (Nat.blt j 13) 0x14ec7fe7aeb65da4b046a0698694e1a30cb65280503e2b86da4b072ffb5a81a9641090432e1ca01d65ea4b05ca190681c7d652a0418b100aa59d0196da95321906994c86414c2e594e013b7179a9654190432e1c60131ce194a810754108054fc32dcca011e1b7d953a07657a92c1009f9fcd03b7387b50ddfd4ee401d50c812b56a2062f299508641075420804197567a062c85e99997a83f5fb9790183c063b818ea06389aaacf614a810cb873804032e6101cbfed8a04ea039802e195010b86538049f594e90ac1d85ea4b07fa908241019b89c5ba14890a8321d520100ee96919b0187e064a89bc3c4c89f896e018302702b14284e0061e8806699ea9b8948018bc062d82e9d52012af753a62b042e60c2010e95a50ea133176d97e65b053e83840210c081065543610b0449000ea2fb665061dcaa988deed6c5f9c2c51133176064d968c187d079143982bc32a4da6ed4b04a88a985e1cf0a945bca90a061a82a81ac1c007b95af0e80c3902b4ba0be598c18752a83c5d1b9c2bc4c56841dc4b82942a02e8187b3b157b52f0f02662673ff1b507a7bd7e512f2746a37730f107d0f21760f35691210f426635d4a810a807d01edd6b4398bdd98418732a6345c9b942b44bd5fc1d44b028c299fbc18ff3af57952d0ee112dc18d216b0b8061e4990994ff46cdee5eec9f5ce45c45d0312d126 0x418242bb17d3ae06289ff9ff0aad3a8ae91c91d03fb61e01b6da85a0432dd8a010cb76380614aa46c1060f54e432d88201d85e94b06db614a8100214dc99fcebcce4aa819f67fb2b2067c0dcc5d0e9418717a52a536752d7f57f310ac44aceec010dc59f8eb8ce0aa419f57fa2b172c067bdbc8192a7b61733a4061c14b801d50d817f37f1b75d94b04ab82c8ee00170061858dc1863061941879062bdbadaa58f418fd0a042942707e45acc82f21ba0770783ff13d1d1ec4fed769928111ff8c2773ea060bbfa9886410bdb5da62a042f406e7063e5eada94193d064c4bd47fea6429045a8f997a077a4005a98dc183b631060fc1e908cb6ad0cb8758041c04d9ad8bac01d94c013f70701b26e3063d5e9cb9818710629c6d3fa994e413e2470101938064b14ee18a81b3d872a04591df978806bf063c5e8d9f5d8dfcc6a89b02c01823b5d873a042c93e82cdef2d7618a81d86ea4b040060cc1c0fdc1b818353f906688af8580dc41831627061948b4189af51dd1ccbd818f51ac00a65430402a551c16e1063edf7ed7e11c19432e50e013c18d4d13ebb690864100b9641048b96da4b051f432e596011c6a802b6060ac1a0fbc1988951bc69197e716922f16a3e96b5063b51ac01d50d013f2337060b0fc1a818901979137368060c81834060f04907ecf906a8d07532080401d4c8812e4)) (cond (Nat.blt j 15) 0x4fd41d4f88ea81a6206981d8dbbd3f4ea4fecfdc197b3ff3e53e70609c9066cc19b1066a5dcd7a5786cf5d4a812b73eb3262ea06b1a442a4b83ae3280b7520804ebc2ea14a01329008520305e95eb7b6a082413e92b6764a82b075d7a52c1065f0be402fb06d3ba3a23f36b1068e818b169508b94ba8fa5dc4d0018b8641a2906c3b93a01bb3ec068e5b98fd8ef01a3773a065c9ff8ab9c6b238e98036a1c817c18ef2f0068f018616b30cb843804036e104100ed84504182ab76d43b04bd4df0fb418ab3cef96c419633b906085acc2d1edd7fd83b86ab7ad062c41869da6e54b06df698e81632a91b04a918e0a8d8aa546815efc7da62a041936006c0184eb8dd8f8c19a506295acc3fae1e01068b4d6a87a6062b0f81ae8fa8dd0ec01a2b72e06599fc8a8906a600ba86004de4ec5fe419fc6ab0acb7da83a060caa46c113fb8e943a0403fa51417f9b7d943a04ba0f82e1b656c13b05a3064d4ea9adce9ced8ae4ed02e98ca015ea62a941a0769b90ec1064b2df698a81001a6150e84da5de9ab8ef8da0e9019ff722064e9f989d8467a7a45ec1463a67ee2e23ba6b23a21a33b406280aa47528060e9027a0d4f001d8c98128192f4772af001a3f48dfcd9dde1ab0ef0d98e8819fd720064e1f909d0029d94416777a15e90ba64380590aa46c10b76428054881834289d0df0dc8acc19ff (cond (Nat.blt j 16) 0x17818c007a6f2068a81a2e26e069d9cb1fa81a14f058c8b03066a88f10005430205fcc198fc96fc00787b6067a0187a0f623c4ea62a400077068e5bbc036e5cc1720568437069c9ca0bb01914e01948a019684f218e943a61b0589cac019e1066946c54ee5ca81001cc1981a356fd6eb6f70689c3650c201350cdf069b9c90ba16e01814d0184efc1b48901964153b89feda6190516afb5d984a04eb019a053b982a0403e7009743104025d0d416aeb5d974a041867065ec8bc006a6e64e6075feda62906e365d281974a62b040066fed9549053e42e950e0106898036e54c1067d5ed5aed1acbe9b9d18419f33ec7a577153f5373eb42d7fd779066f4fec026151c1064a10a019a24fc009843307fb64864136120476ba85a04ca42ac196d73b852a04074cec2a03b2d8e01466cbeda7a07fb6a1241013bee17652c1063738542a06e1364ac1542a91b0419b3014067d9af819e4067a0fd4b068e41a307727306e67a42aa30d0669003b6a5014f500b985204c060d3fb6992411e30648cdf52b5de43e928c2bcbf019617b7fa6430906d765928138039ac90b019f06b86a6066f819e2fed9429040365d101066a0025d08c15f33f13b33ec000006f041a2f06899c98a802ea54e0100a975504dd4025d4c81538742a04dc95b2a5908641fa642190403659101ed9fa6b0400648c18e13231e4 0x10688091a85fe5112cf3400f706bcddbc2b6a5d086417f206bed1894dd08281073003d0c8c1b2306ad9db01fc1aa206a901aa826e641a2200b973205600db963061f6592810ed83b642a057d8a653ba2b041a994e842c1067921ee59681178feda10904321d4e0136d8b686c152a0fec838060f2d8a810032194e010cb6538045d54a549c3fa1ce010e87538043b21ce0100fec84061f2e5681ecbfa9b0400be6c2f5ce590a810ba002f0036dd941b75da2b045a81a3283b652a04bb7e99486412ed0b7002dd1e01d950e017e27b217f2e77c19e4067996309a09e0e5b800b874407fb690241feda419057e4029900c16e06b00a223000b8702042e1c42015245223f522a00b75050401d440010b865180569d946902c1002ac1ab072f5712b74fd579178fa653290450a957a002a52066e41a6b7331737a506a941aae72172d69f0608d089fbd7bc1a29079a984219053e13f13e82e108201174a9653290440b9642804fc7fb6592411fe2b90028ea590824107f0740a100285189df41a7d06a99be49d91b8cec18277a73e627b56b2335c1cdfec280fe818215e700281c534741b260543108041a317f16f74a733672347d068bc1a330723490659464604617694274694364376b75390600cdf43a81912a4197b6be62c10109518defc19f7426060dc18fb7cd9c02a151c10e8066aa10ea42c1))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x659750ec10ac005dc8c94ca906c12320e4965da4b040174060b97f81a30feda659057ad4d41b6f36d0cb97580418b006b8818a000a765004998029884c10726f606ab8fe01b75062807b03ac02e5940106994196500753230418be064c0ddc1bf408731080402e5d48106981d4e90ac106b66b5bb0648cfdc1af90619d2dcfec03fb6941fea65490402a595c137700a9647057cc029d91c16360ed965804bdc2bc4981b745e10635b9069bc1a61068dc1a7583b942a0402e610811c1a6b281e250a842c10c1ae606b8904524dd0e842c102a550864113b0854208052016df236596810720c854380529c93c1abf137020f2dca81061dc1aa907007263f53b642a04d753ba2b0401d4c5c1068aadcb686c10075211041aaa181ab806ad2152e8ac1b74d92b042150c2010cb743805dc8006cd02a04ac0215098185b964a04006ca01b3133400b753206a5d50a4175b964a041aad125017cbed96a042004987801ab44e8061901a767b406cac18320606028419fc686c5c08753080419d59654e842c171975b0048ccc81ab106b95eb55fc1a2d323983a42b07fb690a41629068f402e60081732feda2190418f506abc186f06ba43b61ce0106cb55c8183c069b8182a7ac06be81b2377606acad4f68ac10b3b54da2b04af83b2d4e01061d41a7f18520321d0a010874208043a1d0e0157207653c (cond (Nat.blt j 19) 0x1181a019c4cc01f0531066a0ef09d41d5a801bf53ff0aa0a9063b01bec3e4062a99e81aac06df8d998068d81a6206d9970096541046ac6b552ac423085410804a894fcabc80762a8b8d953a04abc1ab306c861ee54e8100b9722043a1cca010087324058b41b3572b641a04fb84d89e1bb89e401e7a9653190659690ec1009653504ba419fea96310907b67e92c100db94304f887f196e50e8106a981af40db6528061ed94a81b6d943a041b2972b631a0401bb4fc3ea06da41a2d0d9643804197c7e40ab065c8e980214c98106cbc1bbe073067fc18b50b965280436594e01262b8d965a0594a906c1270069ec48c3a5ad4021d51813fb5c1aa82b8b74da1b0509421d04201266006c53c89dc0215090106c9819680763bf086bc4b46b44b001af063b41aff30d06f8188d8858b53c0ef8183d0ed983804a06be9da21ee58a810ad069cc9d8032e1c010ecb878057063edc943b5ddc1b3b067943fb21e01652da1b052dc19fbc8ed65a04bfae3590e81ed6fa4b0401a50638c1af5962da1b0432e58a0106ed17dd7d4183d62d068fc1b675f95fb06ea1390ec9d061fc1b7f065fc8e17fc1aad83b962a041b30067a019f47763b8964da1b053c8fcc325cca013a22a4103b65ca013a50ed2d9fc2cc8edd6e50e813e536f005f52f888bfb695241370975d43b065f694e81101d94ca013e0 0x1dc974190403a1d5010ec973805ab81818000214c90106ee92d418e0070cd15ec6257be062f818f60ec37807b6ac24029904c1068c5559ab5d004310307fb2906416af3663372590641da65319043b25d601759643a05cdd2900062e01c2b257917f41c610e4078062d818ee064e01c38072d069d2b90f908d28dcd85c01966fda65390699750ec1064c1a91406b91ca590681ecafd4b043b25ca0197ca43a040062c41c2400ba872056f17d41930070c01c635a536e2458870ecb73805a9c0072a81c2c06bd01bf6062e8d0a8063b8196c6a4067c0192a071cc1c7e072b81c795f3060f018e45ab067f9de16b81a707ac5a400753200568801d8c801065c3f6990641da641090419fcda63219055ccc9d042810b85328050da61690ec1b5ca63a043b26160153cecfda9a040226070f445af0097653057fffb659641001bfd06b941bfb5e416e0679418b5060b4357c2ed7692ec069d5df5e8c1a612ad0af2ae0125f2fb6a6810770088018fc06eb81c2556142f069c90d8af532b4571481c7006df8192c066e15a4bb01c310e600c8654041c282a4062e5aa41abb0a40ad6af673081bd02001fe0708cfc84cc0369450100a410304029440c1965a41b041d944201007e0193606da018a606ff41bbc0ed96280598f23b65a81962a41b04c163c95da4b06e57692c187c953a0432e54e01)) (cond (Nat.blt j 21) 0x17b162d0f287b943a05c91c803b2d96017d30ecb72805391ed01bfa1310e73624f5066d0788db8dac0064a41c7c78f0ecb82804d0649818dcd81a68062a0485a643a0616e90e8106be9ef807330699418a506ca41925071e01d98c59a81d211f44b87a34f0539072d93072f018ff069ac18b34740985328041957de62e9d68106ff51d9d6990e81754a61b041af50b87b9741a60b05d6e90e8198b752a04e981be87b882b741a040063f01c6f06d628661071f01cf81eb4af77a5304a37e64402ea148100a985704d5f2072ac8072c418f40698018a8469064c01cad073e01cff071d01b6052b1334a047e26d071886a43b2dd6014a75ec008742405bc01aec06ba11a03b41be81d3b41bf2069d9f0638002e5c9810754221d0d91a802e548017620ecb528040063d01c67065620639068e818a206488f063c9494192a2662c1abe30d06ac0e2499c7478070f17b01ca500ba862041caa063b51881c73073bc7881b93a1406fb454a67b94a177106b9c1ae3062ed49f25f592c1479651e01c0ff7f69842410eda7580518c0063bc1c620605fb6340ecb8380418fc4725a07ec0087326041bbd0ecb858048fc19d3843a14ca01073c0192123d0eda948041ab40ed943804036e51c106a903b2d0e01069cc1a2d061d43b2e6201063913dc1c2e5be065981c66073a41abc19a5bb3a45a1d6d0ac1 (cond (Nat.blt j 22) 0x106cf4ec4ec81a0f90ecc1bbd7690cb8538043d6e17692c10f601d90b67d6b5081a64061b81ca406cc80072c5d8ca67c6b4068cc1c6b005321705fb01d75633067f81cee00da96504036e98c177a06eb1da067380f012722d0be1fe521973a42b0488ff6908241269e8fda6a043a194e0100badcec02ea58c16736ab068a01c3a62b067dbb690c2412370f5653a41b04ed5ce8ec5d90e06fc81c7616700b9c1a25070dc1cec1661e61f80f31e77ed0ec2201fc1fe00b9819e207642080599662904281325410a04025904c12303fd06aaadd7692c106fbdced90a8173b942a06d93686c117d1f3001939072b02a99959f81cb9073897f8deaa5d506411f056c00aec1937072a82a198d9f01cb7073a01941cee064c41a7d06395298ef17f01b3756200a9541044fc19340659819b6073a7b6bd92c12271b906c94029d04c1061c81c244be0ee06fb032a807615cb18a458cde6df694e8101ff1380ca1d068143800ad019300728c2858f19d41cb913c0f0072c08886d0186e070812e8192e066c0a901c9c91cc07a01ba64fb85b972a051e81c294b552500ac8192e072841fd8e99cc1cae072fdc073941928069d018bc47d3b306be01ce10611819a606c91cf01b6e0694b2064b1780206bc0182c6c188a888801bfe7264b8143a0006695cec1a0192d072801f98e59c81cb6139074a47f01ce0 0x41a650a4008753604ee49f1ee9e89e981c7a07923f00cf41b330746e66fe67e073841cbd301aa300b8742049949c1e917b08f87b74da2b041c2f008a08b81cbe33600ce41c1b89be81a77064acfb44f8cac9b81c69220001bdb85be4196a06cb81d3400b9750048bdd52e8ac107b072e8cc81c4fa81c149c1ce4001cf12d97a506c6be6f6074c59d8037298c17ba009765006a5950a41009654504fba596a52c12ab1bc52a072d021d50a0132b0b7653805ec09909b19cd2a1ea1dc9dd81b81c683be0718803260081269068060ccf861ed90a81165071e003ddec189ad1bb019b972366c068ddea41a6b068f41a31060941ca33b006b8da31795ee5ef56dcb241cb918a994fc6dcfe0181eacfd1e9c1c35273068cceec995dbc03b2d9012670ec652807a3f71a81c65da4b0403263e223afa6531904fb94d81c330f353acbed98a04c8c069ab1b91990c9d506813bd3bf3be001cbf32161aa9b89989fece9803695141068981ab85ba7b252f7f6074f517aa06ef01cb013767243b0c87328044dcf80ee41b71763767065ec8cc18dd074a81c6b5353af1ab3b387cb65a0449c18242ba1373e0070c80072edff5db546a66be63e068a41cf934e7a706ee5dd41d66069b41877061d41d6f0075321041cac1af00a743207694c86414fc00532150589c021d4d013f97a6074c4bc6a614c6417f1))))) (cond (Nat.blt j 35) (cond (Nat.blt j 29) (cond (Nat.blt j 26) (cond (Nat.blt j 24) 0x1062a01af42e30749831d50e01074b57b51cd91bb0cb9528046f254b686c12a4c8ed95a071fb656812350c85208043fb1ce01839652a04aebe9948241ecfdb8a076e7e9ac1001d603a2763078a01d3206bc9ff00321cd010c83108042c4182a3dff01caa5a0983a41b04af819fb00ecb8404321cc201072e49f819af06dcc1d2b27c83ba62a041d6627f071b81d3006ae81cec2e706aa0c7f0068a81a2c068b81d78076841c387f4074f003fb64c1369edfea9a049f0ba0fc072290cb9748055cc1af32af007530204c061c81abe073e3fa9086412a443db95ea4b060e550a81001ab2073901a70075e5f901a81807cc8e3f6588641001d30733074881ae20749827e60689028dff1fc10ed68d0f05805c81bcaf0073206abc1ce106dcdac81a7d06ccdfbc1da20768036e18a0143c074f5fa9185ae46062d83b6992016be0b8742804321d0e010ed9858041de0065d81abc07480ad80075e9cb15810f18941a716b006aa5cdc1cb506d9c3b21ca016ab069d81d7b0cb8658041a65736075941ae906eec1cfd073c558d589bc01c792e90ed975804195de1afbb3f66281001cdc01ed41f1bb9c981a616e506cd41d616a600976400402a5914106ba6592886c106af001950cc172e62c7b57b323214cf41f5ab52ec25f15c1b80073f81c5fa81bfc7b8068f1ab15a1b801b30538642a041d3b (cond (Nat.blt j 25) 0x7699506414ec1344bffed410904b06c98d986b41a7a0eb8738043ee1ce01147d9dcae3fb1a81b3c652a07197b52c1001cb2b8ec96a043b260e01dc96549041c00060eba3f2da81330001a6c0b97548041877072ac1aa3077b5cc98801937063aee729968197ca65a05cd99fc1a6b06df5d8c5f87a60ee54a810ec9748043b25520106d9b725486410874308041a34001b27074e41be90eca658041dae069c01a627fc0fec9580478003fb294173543c72f2b6b8ea65a041a270feb83807725c864183b972a0407a206bfc1d310eda61804300a6211041bb5001b81826060c8bf0588aa00075ecef5df83b8186706c060e41cf92be067bc1d6b0739d6f4af05072e49edcd4183b7bb072bc4fc5801d7106bec1d2d06d060c41ab907788afccac4060b599018bd0b30a923c27a66d27923a2f21e227c962a10b041e03e09f4ac0ad01d3c2ac072c10dd882810a12ac001d783ba0eb075a01a4183607391f77b06be01d2a271430061901cf62bb067b16e8ae4029085c13272bb06ebc18377b7072ac4ec4f0ea01d6906ca41d6d076d41c75060c43b2e5e010cb973804999f5b106cc48060c41cbf83cb92a0436662b263f1e41e62b3067b0baee4b686c100bfddd418ae2f5db953290478402550c01790e51e2e5368ac1074b403b0771076b0becbbd400c873204b9418e5ce842c106bb81ab4 0x48a41c01b6806de14b8ec01f818e0001dfb06ef41dfd063f41ae766506a7b206e0075430058ec1a81b24079b0196a458e402994c816ff070ac1ba706d8c1e802e94c016714419b400cb980041af50e97538041df006bd81d70742a61b041d7100ca93204dca4ed50a8193b742a04f006420504306684db4197d06ad578403fb25015be10186a01197fb59024130187e061c03fa60e0101a06af81dec06eb81dee077c018ee06ae18d9b71e8c1b6e79f078f81ae80c9853804a064ec2e994e016296f006ff01b7806cd03f260e01662754a62b05ab5998325d4e01077841db306adc183f061ad8b17ec1ae70758c02ea4c0193b752a064e990a815b2fd6421904043877906d90dcc1aea06bc999e997692c176d2e5da654290418e0230076e81cf27aa7a42365f4335839642a04036908c1fed42190725bb52c100cb9660432594e0136cdb9654906d97b52c1062d8db43f21ce01c8eb96a0723fada81ebfda9a040076c41db70789418b5069fd7f401d94c810ba75380402a5d5c176706cc93cc02194c810065435041ab6077f81dfc4ed21da41ce67714ee06d901b2a063f81de8630075f01b2e15ce81aac2243421fe73c77a0108c1b61075cdd901b2f076cc1b7306ad41dab076c41db706cec1c2373aa62d41b0418ac062a06e54c1106e98389ac81b62063f01d7ada653290769948641)) (cond (Nat.blt j 27) 0x4182806cfc7b8196f06ce42f4029d50c106f802fc1cdab4da81881c20078c81ee906cd81b7807af9bc402a190c15266eb6e4073075841c7d6e900ba5320402e94d0123b06ce59f41b690779402ea4c81932a61b040260c98107888f063b9efed6219041a63112328641a0402ea080162f077ac9012e003fb59414053cca15068100ba83006e17592c1076f80358a4260c8201062dae3594e811ef6290778c8bbf990424162a230cb7e64b0404ae22323d3b400ba822060ad5068100ba8320419e582a641a060ca986c1fed6419043a60ca0106384006eb1fac1b223e4073901a2067a32e11f9c1bb20a206ce01ea207589fcc1e6a6e6141df20c1b201ec6ae2a6dc9754905aa07a9fe41b790667bb27f260063cc9bd6fc2c578158478c1b7b27826d012901baa67832c005321305f901baf07f7f06e30087526041dee7e706bf96074f8ee001950dc1079f48e18fc192966a6ab0730a300da65305ed81c7fb595241061c4e062cc18f6e5d52410e8296e1ca5946815b8da6510906997506c11b90875108049b41f5d6590681068011e001d50d4106df4dccffc681af8ed421d4c601079c81e7b063b818be67e6ff0c6b0f9032e5ca0167b00a88a9018e4160530001e21079bc18ff06ba599c1b01b41b9ed01ac1aef48306cb41b7d6a27a97818fd063e41df7074b41f83fb262017e07f4781864 (cond (Nat.blt j 28) 0x14ffcbeda6a0458c007af13f8307ab81c6e0ac22f066a0183f0fb6f21ad065e81e3a3ff06cc01eac078a1bf8ff45983dc2bc1c2a23346c065990ed09c8c81c64fda4219041e7d001ef8066a01b726f00f50f60f71ef3a4060f43e41f2107df56d997ac067d81bb65e20669978c1db84c1970065d06dc5998d83079a01ab606ba8029085410a84404fa07bd8183b0f75dea9107bfdbb8e881f7b067d17817847b4196e1b506ed019a4076d8197216463400a97350419a506dbc3c82a9b917e81d3f5a00f30f45b33290a557e06fd41e41d90c6016fe387e4c981a7a729541a04cb98ca9950424187eda5a04ad0ea4025cc4c11832e4ca01b9da53a06e4f686c1532a10b0509404ef932a10b04ca504281422b94da1b0404eb074a50e41a65064ccc880060ac39c777a067901bf4065c01da406e90197456f6f96be37206df0186600da655043adffc1d271f05a91e80698caf0c80183b1eb321064cc1b65078d442a0060f41b63feca54904b897f0193697ca53a043ccac4fecabc1bbd0139818276f52b90670687fc4b606e801970076895ac1be406fc0196c06de0b9818b8065b81d42e018fa0b736797ba53a041c41a4ab41ac2d03a0007b80197006ce9ae02f42f82fcdb15f8188182506fc03801bea081bb8065b82941da0060c5c9018c1e3006d06181f0138c182406fbc2fdadc2f01be9 0x17301ec066c17073f81f61061f48c82076e1d95cb5fb1ad90d07e17c0007be54ec1f602314019ab592d94078c5fa49b019e5077dc19b372f1eb066bc1c7907aac1c3707f841ee93ef3c1a29141b2d7e71ea17f6ed066dd2f06e81e77079941e37078b5ce41e6343c73b3ba3f952a22406db52367fed962906a614ca41078b5acc1d2f4fa63e062958ec8848807d50a54aedf659281079a10a4ffc5f91b45f4007bd54dc1a25268067841df3066bdcac79c19ab0678c1bad07ccc187862b7e70cb7548058a0021d51011300738edf699681066b802e55081079841e31078ec1e3373ba61a0402e5d08183cb52a041caa16762906de8029840c1b52da1b0518c008186e0739437bd001bbe72016c32c001ee952b071a41e7b065ec1eb96ff061b01ce31ba0669c1e353aa009621304025885c123a066cdca41e6542a07cb9ce0f8c44a400b9652041dfe7b61b8065f05b069ffb658641078bced07c1a84007cadbe8eb8b07ad81c760b4242065d87c9788007b841ee320a07ad41c750b3236066bc18661226f91b4066841e2f7251f2066ac1dbf07784407acceb43f81c3106ecc1f2a2bc0d7ac6c42c8ccc02594c8143e1300f4001ee1523201eb3071cc2c48d019ad06190481bdc6c8197f078fd0901b35073e41dbf0fc0b41f6065dcfd036994e0107c9c1ea61e6654ba2b07e9950a4142f43c))) (cond (Nat.blt j 32) (cond (Nat.blt j 30) 0x176e22a067b819f8072e01eea075f018bb072981c7607dd81f7f069e90077f81cea06bd09f832dcc20107fb41feb07ca49fc1db30b9742805abd9e41fbb06af81dbe077a8ba5eb81e3e07d94a709067a81a7a7aa0618c1d68c86da4b0418f70ec865806a610424115ecc1eed7a952b841a041eac0c9c50c01930d96fa4b048b405724ef3b106989ee9a84057107994bd56b09b8ec005eb72507eac1cb07b007ba0056f7631ff0678c5069bc1cbf07bfc1f6b07f841ae9275670076d4b80f901e3507dd09cc1fe907ef40295088126f07edc187c076a019be062bc1c7a06ff01c203640c8532805ef8ca98e419fdb8da65a04db81b7c07b89b88f89db4db12b8ead284f8cef8ddc007ca41a6b066ec9f019f50789dcfc7ec19bf066067dc1be1074b41f6707dc018ac401fe507bfc1b7573666c076c4eb002e995810ba5428049a84072a4021d4dc107b80ce0cf80214c88162837e062e419f76bd47b3f377b066cce8405662c1efa07d8819f206ef01d2806dc1cc599c1dac73a1f6066e90dc1fe50699819b606fd81bf8071881f6b7ad3e9078e99a8ba9f8adf6992813656f5076dddec8074d7fa9906415f8060bf2e3a9ac13225be3f7066fc1e351ded03624061d4ce2592842c13b047701586df690e81b73da1b041b6f474001ef2062bdec018b007ad019ba2fb078c216e50e810019ac (cond (Nat.blt j 31) 0x1001f7a07df16f8bbc1a68079e81a3646d16a0cb971804dd0aa81a6336d3f46f82bf07ca41a21068941bed068dc1a650097211053c41eac66622885cb92a04e8cdfc1f312fe0608832d90e0187ed95a053ebb2fe9ac122e3e61672032550e010e10e5654da1b06e7590e81c9ed65a044b4007dc41faf2e4068f41e6f068ac91fd6ed771063851884fdbd01b2d3aa77a3632b53707fa07bfd3d01f297b9db95219043a00254c801b9da43a042f8007db56bcb801a39079ac50cb9848041926077d18d4fb81faa068987e1ba1db018bc43d13a0a907eccfb7b67f52c10779c1de106c9cfa5dd0cf4abd8e1fd01ef94ee4bc06a9dbd16b1ca54c6812a8001f695ab2bc068d41e670688ddfc8ec19ff0a6070f41ca707e9c1fb0067ed230036a51813c1b2438f99f80457852757efed9419053dd2a4025908c12e706d881ef47ae3be07af1ef5c8818f407cf0bd418f9063e80301b21381a25063a01cb3070e48f0df8308df59cc19f96702f62ed3a70019f63472ca7bc0a107eac989ddd8e80072841faa067d5de48d419f9068c40369d9412c0369d10120029d0cc1473068803b66020106ecc18e200da644040299504100a54330498802990cc17b35792b907cc47841c88e000c19ec077070b81fa1062f5dc01cf2076e83b69960137b07cbc1d334f61bb22a4af001f38067a8aac1a24078d819f2 0x107dc41caf072cc1ffd071e4a5ef5ac064e16c41bb3973a62b0419a207db09a8182073c067e01f2a5adc3d972a041f2f65fdc3a05cf3b67d96c107dbc037254c10c1bee06ee1bc01963b8d954a05fa81c7762606fac05fa181cac5e85ea06d83fb698241074dc1f69edfda9a04192f071c03cc1fac1f806bc81fa8075a01ff47ec062062a15e5589fee552982c1071cc1ae10619032d502013215ac5f15b0001fb30f0074cc1ff107fe9fa4c98a941a69069fc1eb1069b41ac323f4a40709c1deb18287b07ea41fa507e8d5c1fbc1d656a076f4a9524081aef07b1c2fc1be72e07f823907de54e0007ec97d0c941a7e06a6be141fa407591af41a7007ac01ff90ef07ea15bd9fd48c1ff0069b128dfb832e60201070941de95253aa064d1f9c1dab56a2715f2237068ec3d54c41cf92f626753226500c7654049bc9b31fb69a81001fae321069e8199cc4186607ab03ac36aa6ab420b9da65a04007eb01cea2ff069e01eaa064061065981e34675b9da64a041e3f0c76438041fe8069908d9c99ea818fa064b41e686b6069a81d2a07cf01dee07fc5e00ed984043b618a01601e28078936e7e92c100fa64504b06da19c81a7067300cb964041eab47300dc867071fb65a812bf15fe41f3d074940321d48163f0ec8758043fb1d601068f88fc0064881ced0c86528059c4ae0fad9c10dfb3f6da81)) (cond (Nat.blt j 33) 0x183c972a041c7ddb972190406390a0d44d01941fed23906ccc18e9060f01d7707ea4036988c117e065bc1e3807f981cea072c90e03ae5d601066ac8b90c4fea5f29928126e0638c007fe41cbd072fc4c01841fe923506cbc1fe5076941fbd0739c1d316fe065ec197a6ff065f819a14351019a485ca64a050b50b819aa065a03fb21601181a6b078bc19ba01e075881db606680407ec819ab075e0007fd41cb9072ec4b1d07f948c41b2b07ee41ce3074b41d617ef060c48f003260c8143042a3bf066981964568072b01a68065d419b7065f01e2c0c1db4065f801d90c0107ebc19a8075d4006dd2d7299281066982d50c201071b80072f43b6a56011418b6125581fbe22a06c9018ba07fb81cb2072d01fb207ee01fba074981dec0a098282806ef0b066b1ed4187000b983405f9c182923407eb4186d7b500b9730050a14b8fd8edc1d2c07290196100b875604196c07dac1970065cc1962065d41976065d0197206bac1ca5421065f4193f064f01eb70658c0072c0485207ee88981b2007ed01ab2071f01cb807590282206fe1be8196d221072881db40cb9548041c7f2350909488ced019a7060940624065941db6101cae0ff401fb822406bf81fb20a0816f3b6bd96c1066941bbb061b91d81bf398da54a04196a018841cab07f943f0d07ed48841afb07e9c1faf07ec41aad071dc1d3f (cond (Nat.blt j 34) 0x1060d50b819f9076bc19ae06095ba64a041a681bc22506aa8300c9754043881878078ac1925019d01db207f902802822073f81832067d9d1ba0a0e01cfc42b066ac1a6622306aa01dac145bc28282740a1c02f81c667650c97548041aab97ba65a056a8bea0f254a81077ac380aa01cbb019c01c01cfa16b07c0a0909c01b6a07ff81dae07f801afc0a1b01ac19201bfb69da4163f5ff7e462706ed418721b50708419f107eec182d4e27ab073a57f0187707dfdd901b3798da75a041820066eed5358ac1b5da74a0599c1ff0222019ac5981dc1fff26b06d9419818fb073d4282f0a1c17981ff9076a41fbb073f41d7b0a19c1841e6b0668941b16d70739cc077bdd15088fe819bf0739519418f80ec965807725886414e8074fc8d419b707fb41fe9560dc97429050ac0667075dc1cc8077ad9740369894107fd01841da407ed81e66065f4f1ac595940369084116007fe49941b3f063d42829073b4286a5e0073dc2861465068ddbc11d47d36e588641069e090d3cc183e53b57a07fa01a7c232066c95f08c20f258a81232001b81d3e1e5db97429058ec1fe1066b419af01981b075f81fb0581e6006c065dc91a6301cbc075e018ec13b07fd09801b3a063c02824073a01cea07fb8283c0618e572992811de80fd93b819ae068c65ee99281069d14914b87b723ae5681069c55d4325d0e01 0x1301f7606d901df2071b02826341eb00a5801d7007ed002ea5081071b4250c42011fb076b09fc1bfe0a1981a3a074a01e7407e98286c3090a0f1d0e986c126d6b25bf2702711c325d0a010e97438049c41be906fae4ee90a8142a610a042395060b4182b06adc1ab527126e441d21493500074881aec06b909c12436415f114c00a0f41d675c1fb71f407db41b3b076949e01bf7079b41f7f06cf41d2795ba74a064ee9ca810779c1c6107fec029c84c107a92552e8ac10a0c498d6d499c99828616a80a2a418b00a1bc283b068bd4801d2f077ac1ffd006421705fa53ec019040c1101ae50e9853805091dfc8fc99a5fb5928101aa01b32073e3fb590a41fed6109041bbc209a88ec18204317fe00fdc90041aa926300fec9607a7f71e81073c71d7592c100ecb74043b1d4e01001b29076dd5a5dd01f734233f9b72d61b041cec23e93cb72a043fb24e0107488067b1760a70a0bc9ec1b750a2817d82829076e41feb075dc1dab066f0283f074941d23301929604077fccec1b4192b0c1839432067f55e819b2581917069b47848a81aaf060064ab6e550a4107ff89a019e8266067989a56c1806ac96c80073cc1d790649819280091730a40a0b09e01b720a1d019b9081cf206cd81920078b8187b064a0067706ef480a0ec1cff074845c828c282b27706dc42825076d41fe70a1cc19b8)))) (cond (Nat.blt j 41) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x428fe07aa01af2077801bfc07798296c0758819730b71ba143f06101baa32e301b7c4ea985b64b05a3326320b4fd642090400a5a43cc282906fdc1e61065c01eab074fc2d03a550e0100e9754046d43dc2550c20107a881cfc0a2d828f60788028702ad3310a3e01aec0a5c41f2600a86130428b90a5ac1f67076e4282b0a58c1de506fd41dbf0a307a071f42d82b940985438040326150100985460403a61501077b41b690a1a64f2e0a811c026149810a2a440a39c255082010b00a20e5303982834071e216e9d2812fa2f700021508c11828311c976a07f20000954260402550901009842206152d8ac10a0b2e1358ac1764075dd0e184281b82d61b041dc006f801ef24b0985b62b0419240a2ac07346b701ccfb6bf9ac101cc7b6be56c101cbc4b4072eed6fd4b04072cedaf94b04072aed8f94b04072847001c9fb5fd92c101c97b67d52c101c8c2d40722feda8590407205ae01bfdb9806fefeda7490406fc6ec01bed9e006fa57f01be5ad406f827a01bdffb654e4101bd7fb594e4101bcffb654a4101bc5b9406f006a01bbc1e6301bb99f806edfeda5190406ebfed95190406e916101ba098406e722d01b9bfb54864101b903b006e3fed91090406e17006e02e301afd5d800a1f0036ea4c100a88183406b801abe27a2e7681d646c1fe093c752a0406ba06d981d300a1981801fe0 (cond (Nat.blt j 37) 0x175ba63a0661698ec1975a63b0418b7068915c198829291c1a25061d0c9d8428153e06e90d841be6177db97419045d18816900486f01e6207ab029ac07df01cf60a0881b2c06df41fee5a7065dd4b81a215a656d0097522046a429254fe068856bf2dfb5ac15a163d5a300b973704186e001f6e381db60a6c46e05078f81ea80a79c406f9803b65941064804891803b6a4e01062dcbb819b307d981c34063ad6a93e55e41b23073c01cae07ff01fe8069d41d2407de81afc06bec007dacb076cc29ae1b500da961041ee60a3e029a40e200d9623045c00258c80100a6325041cfb1428ab078bc1af206398021d4c01077f819ad068c430a90b7073a8ba018e100a9835053bc1926001f64101dac078d01e7e7705a24374f106bd01afb06bcc1cba0bb003078dcb924ee98a812e407cf001ab27a070ac1df507af428ef078d41ae00a89429330a4acdfc1c791250a29428790a184283b0e70a5e41c29077ec29a107cec1eb707df41d31074cc28eb0e83c1873068bc021d508107cd150e986c10cb8548041c3898ba54a045066065a83a6152010a3c01de406ed02610c2010b307496e1758ac10a1d00070ce4ee94a810759821d4820133b0e984380432610e0152a610a041c3206eb01b76077e82c828760f50f60028fd0789c3dc28772b40a0b41bfb07994ce01eaf0a384297307dbc02d90941 0x10780788019e106d94d858a43260ca0136f065ad5c8d981bf9b8da53a04196c0a49a632dd681573365001b330740a1b87f8bb41c7e079a01ea407ed019c1a681ccd802a54d4100a9537041b819c0254c88100a6533040260c8810f2067d81ce706cf0f9c1a7d338569001841b829f11f806507ca8293c079f81ee807eb829e806cb43fc036984c17b9283d04944acdb01946d01ce5009632704194198ca58c681074fd600631030418ed101a2f068e56063a97078b1284484025cc88197d643a04006c9819c28611f10ee366072fc1a7507e841c6f0f82e0071c41e3b07e9c19ee066d883bf0fe57c00da643069d7592c115ea4193d001f7e071b0287e0a6981e6a5c02a614c106c8818c283d1ed2bc07e8c29bd1c19ea061f019b2a853219041cba4a3069c01b250a7bc35774c193a75ba64a056c56c81bb136e06fcce8c5b94910a53f418f9063e8007e8018019e72b9061e41cb806c8c1e3a06bfc283a069b819afd653219041f790719c28790a6847a43c01e6f0a6e41e375bd067941b310678325f596c15215ae5af4fa5b6063dd5dc18f601d1e72b60a7801afc22b101a220075324041cb40a4c8e90eec1ff80096522057d4022807dd01c620a1d0297c07981a079a87903acf932a41b041f7ddb9321904b07de01de007bd0292607ac829b21c1b2f46a0a7954956d89070f85cd15aa)) (cond (Nat.blt j 39) 0x15b107ca81ce072ba61a042e9842013e80a5a03174078b29d750ec1069f1fe41937002941c66064d8f856c01f22002ccd0a8d88f42a81b7207cf41e2d628627063f588168140828a116a061d81c63002a2c0b2078b0c07cd81a77067ddf07b882a3523c0a906dc41f3c627626063f17fd5fd8c0cf889c1f6e0a68002988541069f829a5067a92901eab06a801cbb07a941ff1078e419fa0eda438040369d0410758656e90e815aa0c95328046dc60969488c0072d81ea006b801fec0ac078d019f54c1a340a398ef82876079b8492e769d681066c01bfb3b8070f727b5d681168752d61b040067d4190192a7ec002a2c0bd06d9829c28a1320072c41e7b079e41fe70a8841a2e3a3063801a419f624c3ff073fc1ce120a06ad4b5a1068a0365d4e01068b01e7e1850e98528041b7236e37d98ba53a041a2c0a2f96e4287200db97705f065e5f9c197b001c3a070984e5e00e07f842841a280a7ecbe819f000a6415041b3f0a1e818b9073e01aae068841a26079e0cb0df02a25079c82d94ca186c10ba85380614a986c106d801e77066c01ca7079c4fd55dc19ea7c1cb7532a61b04cefd94c8641077d41e23067908944d8196e0e70eb132328074b428b598ba43a04cf4293e36b0c2c45bcd941bfc0a4a82922065c20edd4a81065c4d981d2d53557757400533b0a4f01ca2079b01fb8 (cond (Nat.blt j 40) 0x1074bc19f2178073fc5c41ee90a9e81ee720029d4dc1074e819a1b5da73a0429a91429a30a58d7ce16e9ce815f362d5e80a798292c068ac036e554100b95220400ef732a61b049e01a075bb205c41db2067846a41cf816a0a9a81ee20a0b81e76068dc02a1d1c10a2cc1ee7061d82aec4210799c1e82a67b8da73a0419e05b60669d79cbcc1ee4378b9da73a0429377880b8328410a046a2e13586c1003a01e62077802828079c01f6206efc1bb8076b01bb706900184a5be07bdc8f039c1e610a9b03f41d01cf107aec2827079bc1a3006e9828e10a9a89c42f999598019a607b841cef07ce41c773a5076ac90095326043a54ca0109532080429b60fe071a055b90a4d019f7528641a0419a017aa74d61b04680ca18428107a8c19b56b9001da4073a81eb40a0803801e68068a42a6507ac82824075c969c28ae065f56d01861001ce707cc41ee70a4ad206ac01d710a2b40602a3807de829ac381dee0a6a019780be078e01b7d0a2e02a612680b533707da01eee633632064a18ad6ad8f0fa0506bb018e9074d81f66622623da6530904ef01ce1070b45b539059cfa81d39071be5ee90e810c973080400ba502a3d2640b106de41f64078d18bd8b819246275a707ad02a6907dd829a8281aa70a6b81dea0a6902ab7073901eae07cd02a3407cf81a7f067fc80064315041aa906bb4325d4a01 0x4324c82015ea5e30080a18018e9102aa937f1262b00708028e26e0077f81d2e0a5802a6807cb06dc1f3607e801a7506fd41bf65a65f36a40c1aeb075fa1f25968166966a071d46d50c81da1472072dd9adc910bc1a8007df8df44901a732ae18283e0639c1bfe0a3801d2c1b507cd01dfc06fcc1bf45f16a20678d9e58fc29f806bd01c6f0a4f82a6607ca82a7e069a41c41b401232ad06ff428bf077ec2f850a0f41d2b0a4f41f331b4061bc03698541074b01ef607ef829f007df02a7c06f846a46e82f06e45cc03b5914142026806ffc1bf00a2cc7801d7906fc40369044106b957b41aa467e720066fc1f81aed06b9c29f406bc01b34066881b01864003fcaa41d2907bcc2aa407bc41f79079617b191a217e067c8ef41d7706b9040a3b46d86b97e01aa73e498a642a041b32067fc29e206bb81f263f30a7c0296a95ba82a0400fc076557a5607bd81e76077d01dae203067c020a5b1bd040a3985cc0501ef50fb079d41df31c021cc881067b81d0a9179d4179075c81abf17d074901eee0a9fc1eec5fa5ef5fb5f16350a7b81a330d7c17c829aa5f3b8da43a0428e3170002a722a20f807245795217b06edc28f2177075c01b26069e41d22174079c82942932069d81aa00a3885bcb9ce9002e4c90107bbd7f01a770a6b41a64b5da43a041d3c0668c006f06ed09fc3d4e5e23c19e817c))) (cond (Nat.blt j 44) (cond (Nat.blt j 42) 0x4306507ef0010d06b880182ae30062c1bab0080a1c001c2b380070acec02029b70096428f60111c3aea1e0100f141be600e101cb200d0c1caf00c09adc0381ce700f0a9880481ce301107ce00401f7d00f07ed8038287d00d0a58003089002c2aa800c0719c02c1dba00a07e9c0241faa00807fbc01c1ffc0060a1f40142af70040abe000c1c3f003071dc0081c75001f652bf1355c286f1e6074f450aca5a9c36b31019f407bdc212006c9000960a1b8af840a0d81bf31340a4b81ae1076b01b620f40a1d01ebc077e01c2b0ab842b286a6078a01abb0ee068b049400a1cc4cc1ebb2bd0c2835077dc1c2a0ac9da941e2754286d074ed8819a03d002bc503987c18f02aac08283406fc44c8292c06afc1daa06d801ab30a1b01d3a0a5b02a7407ce078c287207ae81f626b007289cfd0fc9cc1ce42750130a1ac4c4aec18f4070ac28ed078a430a7ec01cc84c16e6004bcae510a1a418f2070a428eb0789c1d370a5a42a7107cd4780286f07adc2ab212607cfc2aa934a0a1f59ada819fc1b780a1cc206ad81a7467c5fc6ad071fc19ee73c43c6a4074073841afe72e2726a20fd004b82b2b66b402868074d829680a9c01f3407cf8ae06fc187a0bb06fb429283a70aaa01d4c420166d076941b3b06bc83bc3b80254c8416610ed9528041c7b00dc957050df714c8641072ecbd003254d8146a (cond (Nat.blt j 43) 0x107c9401d8c9010076426049cddae90e8107ab01df80a8b829be064841ee83c1d6e201a2526b6ae009cc9ec1f2907dac2ab3001dc2b42a41f82902b01e82bc1d3c0a5c01801849b01df606b855187070e4507af819a40e76328042ab176eda5a041f68a5d943a049dc00a40a507c06c0a00a807a0a9076077074e1d268443b6a1e01a86d95b041c330a6981c3d00da843041f3512e0630c75328058681df43c1dee06ae5b0aec81fa60aeec297e0a5e81f6e079908c49e01f30a42d91b047070dc032dd80107af03fb1da01a85d94b071fb61681064e214b646c1002801ac18f576ba42a06a1750ec100da855042aa05694f646c1001d41a81e418de07b06606706c07406d0a4f01d28348e160b75328041de5067b8b341de70cb6328041de006aac2ba4063a4d07c989b890a5b0887a97e52c1b6da43a042d0fac2a600a7d018ec301976381aa045c8214ea46c176b852a04194c42010a9de0c6a42c162b831a04065206a06006f06e06b381981c5c0610635089c9980194c801073f42a54ca0122c064f81bf7076d81aa10b65328041dbb065320804296a07084292e079f01bf60658818e406fdc2a70063881f2800a85370616a50e81236832a90b058a14c6816f206bf7fa94c641cb8ea5b041a700171d106218529b0a58c1bfa07bcc1e77065ac293d0788c1bb2677067f41d23062fc7ec0 0x43c01c41ad10aff81ca90cc241e6607776ba53a041dbb067ec00fb0f80eb0f30e80fc0ee0fa0bf0e006f0681b507ef0c076a8ad81ca4064141e30067b0b9a0ca546c1632951b041b24b8d963a0400f40f70e40e82c1ca3076981fb8071dc32e18a01071e02a252b3073d01e61003a03dc2e83d090690630758002dd94c10c19e50798c600b8622041f520aaf800f20ef0e20bf0e30b7180218c801071f41fb20a96438041d7f2ab2af2ad2bb0c1c7107ea41c7a0a7e41e252a106bec1ba6002f02d03b83983803071ec18c19e0069071e41a21aa54e812732800b00ed0e50e00b10ba0616869c1d7c0a7b01ca306064707e901d312b80a6c81e361aa365528107206c0a7ecc07c94193ea54d91b041c342be07ed0da8d943a042ea0ca01002ac3802ec2d43a02fc1d776d407dfcacc1e31862a91b041d2b0a6b029a007a99b5540a7981f76078801da6060071067999070c052b026c62ba51a07e54c86410aac2db654e81002c029c2dc2a01f7a2ae585f41c79b6da53a046902aad298a150681181e2c066841aecb8da54a060ca442c1541a90b04ac44b2e13646c1002c01cba62b851a041fb8851a90b0400a607e0ac0ba0ad173064de152a46c1678074f81e79841a90b058ae10681001fc1f82d42a02b42882b01e7426614c864116e532a91b041d620afa429720a5d81f620aae0018c84c1)) (cond (Nat.blt j 45) 0x400c2baa0020b1ec013c0a0816081f70782a3807cf01ce5004a04a84f45804fc4c04ac4d04d418818690a2bca073a150a8841a350ad8c1da90a2cc19b5076bc30739050a8dc1de4073a41cea07fec1fbf65042410a3d113000ff12813b13912613e12d129133132060201da70a2c41dad0729429ff068cc2b614c1ffd0619c28ad072f02a3b073c81cbe072f41ce80a9a4283907fcc1f2dfd9510904a3c00fd12913013c1311277860769428af076ac2bc1ca3442a39073c01ce028b30025504c10a8c8d76ec95a07fb2506411829b6a8c943a046901b800ff12113213013612213412812612c12412b301ff66418600a2981cb50a7e0d0a7e81cbed953219041d780a29e192a46c1072d43b2a1e01d95410907f6550641dc9541904c9904281ecafd9b042dcc8201075f6df254e81003d03d84a449c4944ac4883dc3ec3f41feb3818350a1ec1caa0a7b41e75201a210acbc300653220429ee072c81d81d6d1e3072ac1c82a380749c01270f40f512a0fb060cc1e730a1e41c71075cc1f55065fddbb2d68176ed95a041e750ecb62805306a07806e07bb18ad50681004803d83983c04903e83903a470a8881cb907ec81fe407cd001d90d010a7ec29f707bfc1ee10a8c41d01d6f0aa843b2dda01079c02ba7077801e6e075cf6a3e52c1071bc1cbc071b83b1d4a01ecfda7a0400f40fc0ea (cond (Nat.blt j 46) 0x10a7cd280cc76d95b0428a8843910b042b753a773cb82a06e0b646c10041b3069078c000c6bc5d41aa100207be0006717c1ae1a41a51ad1b006c06517b3715c1e3d282881f42921077cc29eb202923060c5ceea0a810a8e8407eaaa32552810764308041d610a1f8017f06a1ac1a01780631a10681741774c607e079101a210a5841a2936d075f448f6a14ca410a7a8c0085430042bbb074f829a10069c5b86845f45d41805f86985d01846a05c419459d00c1ec1d828fa077b029e4074cdbd8e641d3a06a9c1e2970b0a69829e80aef81df429b0689b7215064100695e1731666c58c5fc69c6901886985e05bc18cc754a91b04036548c1373366078c8d076b81df4062bce0a3e321bb56c1b3c862a0450a78801950c81073bc1e220a5fedf2a16810aed83a365508641067f4017f504fc5a85c028f207deadf255281077f82dd0c2010a6e02876077802d404c5e85ec5918404e05d05b45a1733d078a654b506c1fd95219041dfe20936e067dc70feca78041da2077a418a3caed98a06db2a1681c85ed4b041a75b3c852a040172139173404f05a05b05a45d04fc4c8580c00542170419f00b6541807aebf66c10636be7829260689c19e6dc85219041d21b6ec85a043fad8e0100316d0a38800c4e04e58d400c4d01cb500613207ef4018296e0071280743108040182ba10050aea00102ba9 0x10020da06afc00cc0a3c400cf1e213e0041e1141ac01141e9a52d91b0400c2dd406700334fac0102bb800470a543910b0400c19c7d818000c9069002212f000d006376ba54a0400c7882a950ea46c10020af4c6f81a230031ec079ec00c2a280051b6063d4011a50010299a73ba52a0400d907cc400c2ba800310008795607588007c1b9547846bc1ae207a84313c0afe41e270a78429ff0799001ae5078c6d06bc1fc1a38075801ae20ae901a39006dc7886e41e931e11bc1b8186b5007d0b1a02935079fcc075ccd883b1d8e01068e81a3907cb81d39078f261508641f954219042be0075f76a3e56c10a9d42fc1e240779c017e1a81ae1a9079386f41d46c8b07ed002615041075e81abb081f25068c81fff0adf41825074e41aba079e41a3536e00c17e474069e420091ba2c5ec1d85f43b65520107ed032e19201))))))

theorem ok : empty (outer blk 47 700 48 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 47 700 48 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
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
        exists_eq_left, v3038]
      cases h 11 13 14 <;> cases h 0 1 2 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 11 13 14 <;> cases h 0 1 2 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748]
      cases h 10 11 12 <;> decide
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_case2Proof
