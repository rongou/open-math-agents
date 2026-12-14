import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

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
  h 1 2 3 = true →
  h 1 2 4 = true ∧ h 4 7 11 = true →
  h 11 12 13 = true →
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
  h 1 2 3 = true →
  h 1 2 4 = true ∧ h 4 7 11 = true →
  ¬ (h 11 12 13 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro p1 p2 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4
  by_cases c0 : g 11 12 13 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 c0
  exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 c0

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1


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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,false)],[(2475,false)],[(291,false),(3038,false)],[(291,true)],[(292,true)],[(1147,true)],[(3021,true)]]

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
  (cond (Nat.blt j 17) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x11610a6321804013f096321804013d0a5321804013b095321804013906532180401370a432180401350943218040133064321804013105432180400ad09865080400f90b743080400e609872080400e409871080400fa0a421080400f809421080400f606421080400f405421080400ff0a321080400fd05321080400fb04321080402c03fb7141003d803fb6d41003d003fb6cc10018003f72d0101e00fdcb0040703b803b72d0101a00dcba6040600372e58101600dcb9404064036ea44101700cba9504054032ea4c10038003b6e14100c00dcb86040280372e10100d00ba9850402c02ea60c1002d803b6dd410000002bc100dcb640401002ea59c100000017c100ba9650402c02e6180100b00b976404006b00c876204006900b876404006700a8760040065780261d9010018dc009876204006b00ba74304006900ba74104006700b974304006500b874304006300b764504006100b75450407002d9514101a00b65410406002995041016009654104050021951410120076541040000001f040261cd0100d00654350402c01950cc100000003c100876260402402dd09810040065425040000004f04019508c100000027c100b74140401801d084010040054212040000008f040150840100c00732120402801cc840100800532100401800c841810040032102040000007f0400001bc1 0x1002fb1d884241001c5d9484241006fc3f72ea01006f43f72e601006ec3f72e201006e4372e9a01006dc372e5a01006d4372e1a01007983725da010079036e5da010078836a5da01008883fa1da01008803b61da01007f83b21da01007f03721da01007e836e1da01007e036a1da01007d87bc3661da01007d07b43261da01003176002177007c07a42a61da01005e4372e9601005dc372e5601005d4372e1601005cc372d9601007986fc261d9601005bc372e9201005b4372e5201005ac372e1201007a03f6dd2010079859c372dd20100594372d92010050a000754270400c68000c5f40086a801b31ac098764804013c0dcb93804013a0dcb8380401380dcb6380401ab1a409876380401340dcb5380401a00987538040161098653804012e0dcb4380401ab0db74380401780987438040139098643804017b1740987628040135098652804017717009876180401200dcb51804016c098751804012d098651804012b0986418040166098731804012709863180401730b74318040160098721804012109862180401740da42180401720ca42180401700d9421804016e0a9421804016c098421804016a1630b742180401680d642180401660b642180401640a6421804016209642180401600b5421804013e0a5421804013c09542180401670a9321804016509832180401630b73218040) (cond (Nat.blt j 3) 0x45eeea190a41006e3f9d90a41006d7a1d50a41006cf21d50a4100daf2d950a4100da6e5950a4100d9f21950a4100d945e7dd950a4100d8c5df9d950a4100d845d71d950a4100aa3b720ca4100dcfb6e0ca410058f2ea0ca410058cb8aea60ca4100a83b71cca4100dafb6dcca41005c7f2dcca41005bfb2dcca4100ae2ea5cca41004d6ea1cca4100ad2ea58ca41004c6ea18ca41005dbb1d8ca41004e7dd94ca41004df1d94ca41005a3dd90ca410059b9d90ca41005931d90ca4100bec4bdd950ca410048bb2e6064100487b6a60641003fc9fb2ea606410049f1d94c64100bc4495d950c641008e3b720864100c8fb6e08641003d49d2ea608641008cbb71c864100bf7b6dc86410048ff2dc864100487b2dc8641003a6ea1c86410039eea1886410089bfb72024100390bc7b6e602410038bb2e60241003849832ea6024100baffb6dc24100ba7b6e1c24100b9fb6e0c24100abc38dd950c24100b8ffb6c8241007d3b720824100affb6e08241002c48c2ea608241007bbb71c824100ae7b6dc8241002fff2dc8241002f7b2dc8241004fba1d08241004f321d082410078bb70c8241002d72dcc8241006fbfb704241006f3b7204241006ebb71c424100a97b6dc4241009b4285d9504241002a72dcc4241001f5d94c4241002b9d90c4241006bbb7084241002872dc84241003839d884241 0x12b8654731b0404a22b6654721b0402b4653721b0402e5643721b0404b32b0657321a0404a4536421a0404af478546321a0402b4b72c80b0402b2b72c10b040333742980b040331742830b04046e2a2654720b0402a0653720b0402b1643720b04027c651720b0402ad641720b0402b3631720b0402a9643710b040274657210a04043e546320a040265472fedb989040264feda98904008e8c02613e046dedba98904023f3beecba989040469fedb8790403bacba9649040465edb854904042decb654904042bcba6549040429cb9654904042723bfe76549040425239ec7654904022c439edb983904022aecb98390402293a8cba98390403a6cba96390403a4cba953904022dfc7653904022bec7653904023be875439040239c8754390403f1b9654390403efc8654390403ed221f7654390403eb1ffe7654390403e91fdc765439040330fedc8290403fbfedb8290401ec3f9edb98290401eaecb98290401e9368cba98290403f3fedb7290401f9fecb7290403efedb9729040360cba97290402feedc87290403e9edb87290401e5fe765290401e3fc765290401e1ec765290402f4edc9429040332cba94290402f0edc84290403bbedb84290401abcba8429040262fec74290402602e8edc742904023eec9742904023c324ba9742904023afe87429040238fc87429040236ec87429040)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x405bb5b8a65b74b0405b95b6965b74b0405b75b4865b74b0405b265b974a0405b065b874a040537a9b864a0405ac3e0765a84b0405aa65a974a04057a5a8659874a04052fba9c83b0405a4654b83b0403ac52ba98b73b040529a96b73b040527a95b73b040525a94b73b04057a654b73b04057b521a9b743a040579a6b743a04057796b743a040575a5b743a04057395b743a04057165b743a0404f5a9b643a04056a654a93b040568654a83b040566654983b040536659873a040534549873a0404f5549863a04053e654873b0404a5dc8ec2b040570db7ec2b0404a1dc8e82b04047fdc7e82b04056adb7e82b040568db6e72b040566db4e72b040338a98dc2b0403ed974c82b04052a654c82b040366b73c82b0403e7874c32b0404ada97b82b0404aba94b82b040520654b82b0403284a7a98b72b0404a5a95b72b040322a85b72b0404a1a94b72b0402fea84b72b0404f4654b72b0404f2654a92b0404f0654982b0404e0659872a0404be649872a0404bc549872a0404ba639872a0404b8539872a0404b6439872a0404e2654872b0404e02f4654732b0402fcb72c81b0402f0765c21b040329763c21b0404bb63b741a0404e095b421a0404be65b421a0404bc53b421a0404b0654981b0404a0649871a04047e549871a0404b4659421a0404b2539421a0404bd748321a0404a4 0x7b6ff22c1013b7b67f22c1013c36e7f22c1013a7b67ee2c1013b6a7fb6281013aea7fb2281013a6a7f722810139ea7f6e28101385893727b22c101389bbf6e7b22c1013832e7b22c1012ff6a7b22c1012f76a7ae2c1012d767b2e281018cd2e6a772e28101b8fb6ff1ec1017d3b73e1ec101affb6fe1ec101397b2fe1ec101aef6e3b1ec101ae76e7a1ec1018aaea721ec101ad7b6fddac1019dbb7e1da81019d3b3e1da81019cb2fe1da81019c3abe1da8101aaf6e7a1ac1016f37279dac101a9f6e79dac1016e37239dac101a8f6e39dac101a876fb1da81019896cb73a1da81019819f76fa1da81018fb2fa1da81018f36ba1da81018eb27a1da81018e2e7a1da8101786a772da8101282a76dda81011faa36dda8101782ea721ac1016faea71dac1018b2eb21da81018aae721da81018a2a721da81018996daa6e1da81011bd0d56d2a62dd6c1016caa6e1d681016c2a6e59681016baa6e196810188d0ddd97b12c1018df6e79d2c1018d76db9d2c1016869b72d281015fe9772d281017f29b6dd281017ea5b6dd281017e21b6dd281017da976dd281017d2576dd281017ca176dd281017c17b5976dd281017aed97212c1017a6597212c1015c2ea71d2c101796d971d2c10024a201794fb15aea62dd2c10178d5a6a5add2c101784f9aa1add2c1016fd596a56dd2c1016f4f8aa16dd2c1) (cond (Nat.blt j 7) 0x58ebb2190a4108aa4ac41e45b803fd1ea5ec7cef40321c9417cef90dc842810627c58fb20842417d8653821b0406733f8643872b0593b92eea5b874a05701cd979a96e192811646350a54308041b8bf89f9603b2e19241cb8e76b0578519805a113900cb874055c94c82d1c846bc3f6a52010fda958056ed7a56d4694b958bd0b079478d98d19826150e01095431806152dcac14bf47b34af8254c420100c9558c191ab8032ea1411280c20a206433206633e32a12e1266336234340b606a06b3725b766143e00f95b1b233506512500c89806112648685707807c3e4696cc6c4cd049196c2a594e012bcec8732904d6233f40ea21d00a5434042950c60126bec8721907b21c82412b3431720b04294c4201010d47c87b98c0372196010a954180692e18e812b5ec863290403f2e950e41ec74329058bc016514e84dcf723f9ec1ba5c84b04bfd7c82dc992eb21968100bb59a13a43f6e92010fdba5804a2f70ef4002a59581201a0eb003b21d411782fb0a9651804a0fdc76804a89f37f3e7369ba5c74b06e931cec15e85fc2324210a954380402e3212fcbed7b18f83f6e9a010e64e00fdb968043f6e4e012ee0fa96580573b736100dc875045bd8851c1796e4f1cac1012e12f18dcbd8b883982f97ad6ecfb0ca81b97e43f6e1a013f5cb86429055b404f5dc9fe8b0404f6db9fe8b040721 0x5b88021cc94132ba4c873a043e9bd13e403bc2300f062e582c186570fb0f20f1553e10a1cbdbcc69839c675fecb873905a9067e22b42b000b86400498db8c7b18c00218c9c10e30e12d68cde03a8c32807740ecb9e76b04e626011e429086ba0b832e008a83a917e2ec8643904021909c14f06eb6ed7276f767d5687f87f600b732507b21cc64126fa64b73b049b0aa8a9a92e1ce815f86ad1e20b9442e83858861c2c157936e06d0a9410804bf61939cac1cb6e72b0652d88681a4b963a072e7a1ac15f7007f0ea06d07f42f17e803f6e90107b00ecb85051a18dfb2e10a410fdb8480438c88c3f6996010b90b86e007becb8549041cc1c01b419802e9504106eecb870907b2e1c641ecb872905b8db855994ca952dc6c1a54b72b05eedba5a84299486011f607218e343f6d96010a64318042d90c6010984318046bcf58d0a8002a90e189fb2194a4114b802a590e0116ea9dc86a04df4e0a43d26a45045fa00b65320400a563a43322062267066e66c1e81ab0aa071653872b05a8472060a138f4042f35b80028d0c58817e802e194015b61d9ad9a4caf2db9d2c1339d0c424107d073a6dc84a0696e10e81ec8432904007c63142a5f93590a1c2c1ecb6429041be96d90e8100b6432041d59d57c7f9c84241fe7432904acf2d39cac1cb5e74b042a54c2015e653b420a04073c6607cd060))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x15e60bf1a213d0743f30760e701ab50e5af85b5f16f13506907e0790601782b826317073c1263801d90c410e531a808a97c93d8680832b3ef0720a95318044fa5b21ce8195c873a042a58c60106b316420a07b2590a4100a950c1a950c459459c4b41841d81c5cd03f856792234ef1796395eb5c5c0ac08259953848edf1315402e594c127e4c5c0b0dc963804c4e94ada5b974a0402a142c6a56a142d161163129741c81b5cc03e8021d0d410a64d426877916b2ab4801d484c10b10dca658069b21ce8163d4b923367becb652904bc5aad61282a927662c16800b9632043fb25a0147c181837329ecb4209049218e5c86813a3639821a05284c2a816bec97419058a8027572253b721a058edc86816a60a6310804b315420a056dffa10824162a019bcfec9bc4c03dcb0606c1b1cc94dc1d44c696e1ce810fda53805ca84e09e088c4c1856d28b21d99bf1be922356271e9fe82109041fc03a10941cb4e82b0594ee0ac1cb5e84b042994c60167a37801998fc84983b83fb2ea015989449849c4c09c111fb12840021c84c153856400b872104ca04b03f6e8e010608d388cd6952e0ac1330954b72b0655320ac10bb63362f0fec958046f13fe8721907a1c842411307370dc9658068ee58a81964c82b07b2588641071436210a0406366b900cb87104021d09416a9a4b872a042b018216ae 0x401d080c128ca4bd9ab028d3f84743982b04c07acb9e87b0404a51b93261e57a87f21e43241bb36a3667b6653982b042c82a029cc42010a6107affa1cc6410ab2720a00fdb638041ec06a807253a07d0734fe01bcd1fddd86cdbc4e898dc01d0c8411bd2fd0e30be2a81b51b41b717e43506808d8ccfcd94d9c695eadb89b991c5627006b601887982e006f147d1b30e20bd16a0f71bc2fc0fbe87432905aa89b09c029448c3fb696012996d0c6812b6ecb43290406ec478646dcbdc5d02a02f42e0a886bdba83c85b0fbd5e981b1178349f9af0c42d42f1a2062954b73b06552e0ac10ab95b874a04cf3b2e08241ecb8219058add0e086c14610543108042a544201731820b0656dcc68101b851b468868c5a41f42c86b0bb02b49dc6902b17841f0ec16a5ad5f808fc29806e046c1a030f8c18a1346846885a01f02c46acbac2b09d868c2ac32e5960100b96520403b2e5416b123be87320907fa1cca411af0a1583d296e592810a9641804207407e5a17b800fe4ff429504201166416320a055f867790b9014bcea06852d406b413c0700a50a026a20216052e3a71a04b4010f9acd0fc5cc706517413b06f0a407f0b077657b17e2be59776c17506626917607e6736b133265b873a04fd5a988165230281d434312fb258ca410771a54fb6ee12a163160005c018710087203057bffa1c8241) (cond (Nat.blt j 11) 0x55854851c90c8ef018387ee060a01b81857c402dd0c013af7777fb0671c539966086810dbdcae43c836d94e010f346b01ef93a5ba4d98da1bad8951b84005410204a53c42d060ccdd449c3fd691965c868122f11bbc04e66e67263656e853a42b7e73734fa3b506085a3a564d8cea5fd41843c83a039c5116888b9bb836e58e01ecb9729042fc04e36e37233626e55374287e43704f73b27fe5ce8963603a67f2783bc3943918fcacdc7640b44600c07b73616e45364277e3060b58f8dbc485389c8818fb0f9741980b05a0b2012f9cc8cc9cc04e07cc7d07f4cf44f06e83b86c848c3f8ba07d43f419c182b7e17bf1ab11fec80ef0f76ec2ae2b20e71650640e82fa0eb0e97794610a65108047d946d0828133d45b800a54b73b06952e0ec15bfecb8329051cdf847c53b93f9af0032b72b4b77701ed1b30e70fc0f70607ba1a40786eb5672e11ec062a0e24c947c06dd96dc868146d6fe2a800e874505a0a7431804de46efa10c4241e873109065b210e810076311041f40601c06ac2fc3d02a823302b50e9060d007227a54ae1e23e70e1720456c061e40f30ee7b117b6b2103083a01947d9bd81a0a8004ad3211e33727be3e67ae1ec32c282ec90ae0b77340ba018a91c59981fc7005401f8600bf9bf92a9e842f5bf0d5ac00ba731046fc6942e43b83a527ac1767f606a6bd5396613ac 0x439839c3ac3a03a404f363e3f5061d42f5d992ec18a5060ecdd038058c2fc58439c05ddec1b47061d0242c0e117d63d3614f227000ca06061cd5e0186f062a567a4060ed2b58f0fc418290cd9252e1ca8123f16e4ea004061b547a2061c568089e52e18e81060e12a98e4fa0183c17b3ee062986d06d8695ff12a036e19601364688f07c1bf069c6946a0032366d22208183626e5f933f3631b44a601ed4c89077477e0663ab1019256ea0b533a0f93f72301bd1f200b9641054d9082811e900e85e84d7711fe95b864a05de802e550413a61a706152d72d3aa7bc0b716b1ac1ad1ae4b6478065a818781b1187986fc182a060a07a8e8b2e3f9ec14836a59601a6db84a076bf2e6811a500de87c86846894a1da1dc802e990410608256d90e810da6438046f036a54e011ad01d80dd548dd8ce2a117d3018e4327ecb9649045a7b2e58a4100cb96505781ff57c97915a86e4186b0608c1821db9fe7b04183a6f3ecb9549047a436e54e01633539621a076e3f9ec11b50da531806976e128101cd4c00ecb9304a00cb985053d9d80c9036e596010aa0b96538042e59460123b7394ac0ab0c8b82a5502011fa62c4b94af0609c2dc59d0fc05ad7a000fe87504f8c182b1ad1a27e909fc47c07c50ec2d44987d12947d404ef72f1ba0a817043800af8b91cd028c07e24ed6ed36a72d37a36c6ef629)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x4fdd57f30650b932b07b3fa062888f89060d818247a9426061894f9aa50e818b2ecb63290402e18c41191e018be6b721ae4ff09e0193206390186a4ee739063b938a10edcac10da84380437210e0128bc84e72b04b23b01fc0ea0e7ec782c8c901d0fcc187b23700b864104183c7a13fe060e94d9a8418327e1270064b018a066f66decbf76b04a00b8723049cc18622710dc854805ad018eb062c5dc90cc2614860126d4b40da8548076bf2e281dafec8a072ff9da81c85e72b048c007296e556252609541080404426405707703ed35ed8e0818734e54e36741f142b3782ab2a500f85f84c7b535f8c196a1e81e93c28c1b418f21a756f76f3ec7af3e84419621adfecb879047b87bc6c9ff53dc18af060d52e519419ab724062e418a91f234706322b22a0c1907e47df25b9d2c11e94c00648c37190e013e0363061a09806c64e72b0419b6bfb1a810057ae188286b10fc18a37bc1e9062a5bf873e107c568768108f5edafcb6a04ef018c1864a64b72b0403b77b700cb86505ea802e194810c51a743a061f9edc79018a46f9643b72b05589d88efc7893ac197f1e64ad062b4680193d1bb1bc0607a21eb686f80062f018b80a200fecb30403e436753f73f3bc0737402e59401509d48f018e14f70ff4251766623f965b731a0418780e0f87432904cc0bab6bfb2681062b86dccb42fc20e4 0x153d067f819e76196760628d284036e614100a9650043f82a5942012ef26dcb96429057956943fb2e601daecb9a04442c42a0ed9658049cfb7f2e6812f01702f142e2ec010f50f81924008432105b9819f46624e516efec21090432ed2ea2710f1cb84329040098310804baee0f086c1a5db83a0403eba9db86a04ef1991dd019230018334df94ad83f6a5a010fda938050e0fbc197b3e747c06388e2b66ad43c1fd5323bd23bcb8720907f2e1ca41cb87219047a8b83fb21ca412b4daec86a055bc70f16326a4422edfcb6a043b594e01009067850b83f6a1a01065ec19754372fb066a50d4183f33cdaecb8a0418640ab2aa0feda98050a50b58b02590c601009543404fc83b619601edfcb8a05d91c80ad1594aa4006085f2a27b3335066890c0183e061b018385686b329fd51a8276572111590a910a1198a98aa0acc079ec90bc186b5676b225fd11a418e9060881b8388cd029108c18ab864b72b041b0183e01ff9c7b042d061a5595ac077f2467060801b0380cc828908418a9064ecacc18e900cb72505d85bf5895683b2c842410c186d57b138643b21b04183a66b26c0d4001a02f1832e07e7ac42906195585ab10f418b5064dcabdad0ac836a196014807f80660ba58cb01f1ea909c186353f6aa43b062ccfec18a37f4279060948fc3284060dc1869251ec231cf1be15dd4f44d00) (cond (Nat.blt j 15) 0x436e99201067061b8eac1a35069ac02a5908119eb5b8da8c36e9da01069ad3e56c54ec1a39066dc7e801c841410c18dd0e606c10724f53fe012ed99c02a5948167e5371f60668d3853d45fc1b81bc369d0e01153c81a38061bd980f8ca23213a0ac1da7e82b04dd54e9c86813c0068d818773f76e172372100c8743041bb6ffb22813ab6f513e0feda68076a7b1ec1012c02c18f018ed068c5198cf12f418eb00dba74041a2a00a74320436e90e0106481ab4edd681bec19a6064f0186d6e94a5062f03fb2da0123200fec8505bd4980fac8d52f1d2608681108e5f4f753a741a0418370dba53804d980633064d819682372614b2060d4d9436e94a0100a53210454dd260828144c69d0281bac843a046018b6e9320ac1ba3c82b04c69082810dba318040063fc18ad62847c07c1f12b5068a528c68418b917565a743a053c17c96f836e99601061b8ab436d946010db650804b993957ed3ac1931061a0a3661c4c8e89b9818384286b4061988d13a4cad7dc36d8c601b6c843a06d8f20ac1431820b07fb2082410018a31e72ab062bd14244e16e01eb3743a01ec60690c96d8f086c1a5db63a040659743a0419ed060919b8d904c888c0065310804be04c529d1e721d0c6411a617c008743305fe8182a060a1d88ab9cf85c2e57212c147a3a9b97c82b043e94e5c868100183106627f (cond (Nat.blt j 16) 0x176b5685270a90a4001aaf063c018ec43c77a07d4260036a50e010da931805d94c65082810018f306599cb4ec819844b95763b57772b85365fc4331f30688818bf2b306d06aa32e0842412b10a97438057980064ddac818d2d81a3b089ec196306a9ddd1dc818e84bc4303fe33f062f01aa50b91aa1e04340e523866f0623b95770018ef0624b57293ae068e819f4141a240688819fc7ed7df948b92cc6a438daa0ed7f21c86410f742e432063986f81a3d3fc0e3ed87219048d4cf29761d28167b37e01e52c6780053100047c199c19ef0646616633a73b36e80cb3ae26a7f200431020400649418e83a700ba761054812cdb8d2ac19a8131066e1ee5bdd8932e990a4106795f88193b1a63ef00da7640439cdf83b6a5601dafec7a076bae1a810beb87ec2b040063f418be0679534a672400dc9850402e9d981cba7329047f401d0c5c1598ccb52d2b86673796ba1af0689d3f45d8f808066ec8b98dccac53b60e63ad067cc786e5b1d2c1ba6c74b046a81979dbfec9a049a80062e14a4ddc1a23066f4fe0ff0fc06a03b6996010ac96b874a0419756fc1204b60b00018b56773743a556c1f2e1cca41377fc873290418ab3f73e11fb019d1ab01a69736734c8743290721d04241062a11f0ef819af2303a056300dba52045a47dcfcc00659c18ae6701e900ba865041a2d00dba6204036e9901 0x4d069c01a6c060e72d90ca414393ec95db64a04ce43fb65601cb962190767b1da81a3d962a0406ab6af2b406c0019ec08cd828c2881a686aa140065e419eb6f476c069f4af419a506ba4cd4192a4fe50e84a1ded9ed11c918018fecb972090445b42f608fcc7ac8851d44989e5ac028cfe96e00573639230068fcbbf21c842410159019756f00668437b246e063e81ae300974320452b806b913e4df01af056a7a357a0a606af82883a960e91ee603e19f9df40562065cdbb819e510adc197f06b8d3e0dec1aef32f38ad1e895e42941abd0b50b6061b819224a44f2061e9c0a10a20a30e942d0e3009742505ac81aec0e7068d1c86602c10a60019e253f6eb13f065f0cb01ae04f52cac5dfd5d828b2e9c824106ae42c42c819b1068add88186a004310104e1cfb818fd47f4ed779061d402a5d1815802a5c98107b0dba638043857c419b96ab22862b63a741a042fc18ed0b30e37710aeb6c943a0406e35380618c19aa21688197473b069b018f5461061fc42c5281d958821f162a18b9cbc400659caac197306add3b0dbc3d5694ac0abc05356e1536065c819a877556c07806ac0d6b42ae5a4142ec2f1395e8c0321d14143ec843109047b596610e810019b46bd53113157c23624183d066910c6602c111dc159c1cc1aab0a30a4065b5cd0ef188cb80ba82d94c60153a06e09df418ef471))))) (cond (Nat.blt j 25) (cond (Nat.blt j 21) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x4021cc9c14ea46906bd4198e2644ae065993b82a548601301aa806a89ee598199036e5520127bb95c72b0656e1ca817615974fa237cb86329057112e53c43b65520195db72a0404b80feda480763b1da81a4d863a040065f96d12f81b41ba80af71d0e3065c81b17bc9b81afc5bf2384e20e84a24b60a96528051e1a610f047e97e76ba0628c1937061e45e51982a5886013eb96b872a05aa13bc1a3a23657b1784e74b12e318700197a5b00ab5c1a41ba46190bf065b81a17ad6061e11e5aa41a3f4ba6af0db943804bac9a41af75ba2334bd0e347d4b1501ae44b7375650e0e6ac069b066a60e40bf068e11abf1d0ca41743c21b055dd3ac5cd38c8c92b4afc5d3613b0ac1a5d843a0406a9067fc192a3e300a964405085a068a01b38b94c72b04883b1c84241fc72109053913f8884ab8fc76a04add28d2ec3b650e0194db72a04007d25b06dd8a2c2c41960696f48061a91ad9ec1a312264b006add2a8da0c4ac23c00a9534048cd0a002a54c0100ba95005ba03b694e0143713d4f63b7a5db64a04e001a7b069e41a7506190183c67552a46500a96540400659019a206abd289306db801cc800100731040429c1936416cccf8032e59c14a1231008754504ffc59c0321c8c1fc8720904193652a52e0a946c06ab47e1188eb7b61c82414a14752a50feda3807fb1c824107006881fcd3a48 0x162c66608abc5c85283912d037f7062063c4453553946446143f2e513f1601f25692b0001a332438d8b56e0031d9141063bf1d0c4241224001a2f067f460e00075437052c82594c6015b3c75310904031d954101889eb81a260bb061898e4594506ee01ae3068e4cf801d4c8416300074315044b950b863b4ac0096532056d56b418a17bd06ac14f58987b0aa805fe06a85ea819e606fc8183e63516106ccc3e438401cc808100a7325055511061a92b52a53818dc1a710a10761630a206a00c742504031cc9411a1066817d84aee9b1cec16c1a7806a881ab2741c9bc1bd10c8606b881abc7f17ef67a67e54a963a05381b0dba548052e12cd2d93cc48c82c37255201128460c95e72b0407a0069cc1a69062f1bcd1b018b8062d92f419802a50c816ec56516706a8aeb219281bac964a04ce3b23ddac15604b21220dc9438053af2539cac1c8fe76a050dc07780a57f052e57c00a9736045c99918901ab42f1001b3b7b64ae001b2057d5774ad7b50019b25e80a106ef038c1c01c43dc18285ff471066993c828188ca881b3006f06d217ad5f9eb95d81a7309631080418697e17b37b16f00ec069e01ab05255ee062b41a262714ba0ed1b400db864051a43b436d90e010ed0ee1abeb8fc7b06d93b0ac1dafeb6a040066ac2f01a01a3607a06ed41a41a83c0197f0795fc06606585e941a76) (cond (Nat.blt j 20) 0x100606fac01c9bd0ac01819fc005068ec0101a64003069ac032e9d01019a5fd4182d062a41afe6a01ac0c1a2907e063b6e9f20ec101fcc1aac066070f4182b06bf018ef06df0b06ffc18616e26e45f51ee52a52c2ebcba643905eb41aef1d5c0c80894eb841227a74fc6e717cc8732090721cc42413ae3613af3bd5807ef0609c76e0115b4bf4183d5f12e757106206fe419bd06be018eb6be5263b9070d42947a89070e41b7806ae0291d81b901b204f914299eb83b6952010a6502f0eed6eb2d8c42411f201fb0182411af4183a5ee5257a77c1bf6066e81af5063a1aed48ced93b54901aaf6e128bf402a550817b40694f0ba5c73b05cec1afb01fa5c0f606dc81b26177678506907902066e53bd647616e16d06b98bddcd159d3b8006afd8f41a247e80f506c945d99dd31a31e300cba6504da9a060fc1b704ea471381ae400a9646051b880a943180590e60ac10e973706198590ff854ff1744fa113a53953f08b1edc1aa7ec7310904ec2e5b1cec13a62f01680019ff0ee16f67030ae544be06da94fd58c63671ceb9ed089838819f752d0019fe1c1abd006432104966e28add20ec4bc06da00321d0014ed476fc84329056a54ed4fc2d436e59201362cb963290549cea019f17ae22001ee819f84b71f5669145d46d4ac839ee9b212c113ea6b874a051c139d5a94e8ac45800067d41a34 0x1cb9f76b043c4d67e7257a763606dfc3654860100d96540490eda94807b7f2ea810fed948045c367b2168116a853c72b06e171cac10db8538040a9db65a0578d7e43fc0065f01bb3068d060f6103e17884bc3f803f21d415e95ad0fb0fa003d036a552010f95e55e10f8cb8f76b043e89cc006abc185f0640632af065dc1b7206eb819e30719d1ec1a6d069c59952b08955c91e8706cf94071b9ec8010c4001165068d143f43f846b068bbe1c842410ef064dc19336297f852277c72a06a84cc57dc8e6936d8e8106c94236663e069f09b550f65e626f0f40f30018019b35eb16ca4b972a04006aa5e75966147563f56c474069ac1a6900cb876041a8df1484032e0cc1066e4192d00dc83505fe4c06cedf8dfb41866071a95acdd81a3c00b971305ac8025d0401068d036e50601cb954390436e5460100985120546508281518320a06e530cac10679c0411069f0c27c391a18c94fc1c32067d8fc919c1a3a1f2065901b3f479068f81a3c06dec1c3406caddfc021cc8413e10649418ff064857ddbe1ae8bfc1a6fb64c83b0436d90601118ac1a6923a954b83b05733552e7ed7e37b93ea067e089a54edcac122306cd08a0018a069d8b201a341ec46247306c95de4ef17c98b14e51851e4cc0197e5b6631980b0692e5ce811fe732980b05cc6602c17b13bc7ef3bd3e41fe22000467c)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x41b7b0ac066d819b4520066f019ac06ba81ae823d06ae18e8c81cd4c848b4c95cb41ae2324363873db2b05bcc1a3b06dc802dc80c10628400b70b3067ac1c22068dc1d833f73f6081b7806190d80fa9ca9e90fcc186a0a9066cc19b9066a41ae706b948e98dcced6980073c01aa24fc002d02d81a35074073067a41be406f981c20063e418fb072e41bb01b846b0738018241bd06a84186c06a9dfd93c1fe818224fb7f0a63b72b05fed3f5d9c1af45234ff6721634c9a4da63a047633406067e45e6a771da8163cdaec76a057ac2a58c201377165cb863090400ac0af067881bbd06fe41a7a4f4a4db73a041c3c06ef9d80036a510162c06a1b44e7072ac1bad4f5063c03fee0f1cac1269371ce81a4db83a041a803b71c4166a0689003fb1d415aa53d863c72b040218c9417a2453bc1aeb4f30019b806ecc1bef063998d18981945aed8f1cac100bb819b606fb41a6e23206390c184c1e6222af13806fc58c8187e3697fae3ddac12b0704d188c19fb95db62a0459d886dc2c1b86c72b041b6101a84187407b0a12e9066c41bae73020372a52012fe7b1062f818e006389a9aa721968172c7ae63d0f806e98948a2c434c601ab92e1853b72b0436a14e0100b901d97d85e4b17430d38067b06ab81ec1d419ab06ea1ca8036a5001062e98d0494be01be10698889818b8062f0deee7219681 0x176b47d66b1e11e0001b350fc3dda99f81b2c37e070e401c84041cb8710904c9018671ba06ef72e190641061f01ba6068b47e01a290b81786751be16e131cac107d3fc06ef51e32d8842416a932894db62a0478401bd1be6bb1e74756793261e11e0006762008542704011da4011cfcc9000c1be146d0036f55e10020709400eb0f0073c41a23064d41933070e81c2006ff82b5906ad41d2d56d101d2b074a47dda0f8060c1e91e89ef1f814e01b2f082ad7c41ab1062994e8183653e6ad06e17e062068d46d5e6b34b40b00fb01bc83a82b180c1d2a0f77bf068881bff070e597a17a3073c01ab4074b15b07d8182f06ae89f82614c601064c5df9bdc1c41bf86af0620741c06f00aa064a01a2006ff41bad061e42615060125dfa152dcec1157b0025504816ef0da9418041964a9db85a0400e60e406ddc1cea102901ba732663c7737af3ec964b73b04187242447b06fa0f7b246700b8733043b43b01b206e642d4a947812247b003841b740a106e90c8d8e418703418ff0739c1aa742c06df8406ef91e418320b5069eca066e402e1cdc17ab6e46e83e84a75e4964b83b042d91d41afd4780ff002f83802f0a06a901b7b07e06e84c80193a063f01b754201c1873060bc1b7700a651204fec3699460106eec18fe517320a05cc0bf88c03b694601562a54dc3b057b01a717627e400c981867) (cond (Nat.blt j 24) 0x14636634f037b064cd1a94b539870058c1e0594b9c1b75074d01bf00064325041c3b37677c001b7c1630760776e506dcc02e1c941074c5fadefcdf4db8e8c19332a9501b703a46be3e43a23a1074fcdb11a85f85261643821b04f853ac192e5281a1098f91953840066d25b6dce8136f370001b7706db8f81b80df8df4da01d2d7e74665e536736b432001c41c1afcf66042606f881b6d074b01be87e6674070a8025509c100965220470cef4b1818a80fa943804013713942206ef81b69074a01be46bb2c1b6706c9c1bfc063a8decde1ad4aec2063b01be636b67a771070c007a706c06b5bc4e236d0649402e191c106fd81c2c1eb173001a81a58c81c2306d98ee070628c5b00068135066d5d8c2c403b1d101fec432904031d0cc1001944c5dfd9a01b613b3061e01c2e071e01bf46b3070f01a3f068f4187c1b04f56ad063a08899c90d41bec696069e4288006377e13006d80ec8187d06fcdac80372e04106cf4700843150436e106010dc8418055fec8429047d0031c84c16a60e633e39ab99c87d87d40701b393ab07198f061d81cf806ed1aac0210c441190341bb500da963076a79dac1068e81a3607706b981ab2b83c71b042a8cf81bea4a53dadfb67ddac13c7bc05848c485a941bbe008641007fb21924137100b864506e1b1d2c1b86c21b059e8ccc6fccc8a80206fd5cd9a880 0x145ad418e5071ed995ca9a9dfa81c61073943e98d98dc1cbb27c06bf0197c068a81827063acc7b0071dd2c4dd1fbd8a51c01ca90d8bdeb8415298606ef0eb474fe01fac2bc1c6e17d0b117f0b03eb0718106b4063901ce45b8071e9991ca43e58d41c28636072e89ec1afb065ec197f068a41826063a81c36070898a81bbf281c76071c819347af561063a01ca8a5b943a058b5eb210f1cac1432870b0528ae5b212c106edc23a84f9002adebad0f1cac1a5db43a04dd418770f6516320a0548018f0005d029c5c9f882a01c650a6176065d98841bb606fe56bc76ab062ec1c7163b06bc81cbb06ffc1dab5f406073863d5bb5e063a070ddc803c18b01cb127267d062e6d931cac15e10b96438058a018371fc72e071f41871062f54d91c81b3ab95c74b042a4c420106fa64ed8868101f8c1c6d068f018bd73277a001fdbbc37e20a9071b32e150a41001fc5b01f9ee5bb41c2e6a2062c81cb21018b04220dcfce99fa1ab0f06fe2a76e1281069f81cc2ec1ab2001f41f1a8018b0072c05f97c10918bc1bb907598d001c3916607c7b607b16867f062bc1caf2ea5a37f1070ac1c61070fdee50ede81a919881c4df418ff2317d4b1bb0df018b306c071cc006e8059c1ec1e81b77074d9fc1f90e89984dcc1d6437146f6e9641b753a93a63a718ea0fa5b8c1938063e0ab832851c02190c41))) (cond (Nat.blt j 29) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x106be81dbb3cabdeb2e3b1da812e82af0dda50b8b984dcb94036995010738c6663007a420738818380608cce0b905d800f41e40f66b666154db72a043fae16010da5438043b550e01ebfc76a076bad9681edfb85a050900072ac3b41c281ba0ec0ee0e74c1d636bd0719c1aea23906bb819272fd4a35f50618c1c7d073dc032dc8c106e9c1b2306c941976fec7219041d23073fc1cfb7fa063fe52a1ca810d95438042550c2011661605ed2a00deb482b2e188641003983886e41c6006b9c3b6a16010da8648045901b230fed8580653618a8126801e9b6a3b1ec194a862a04fd4fe41b683f8862dc1b0400bd2a9fcb6429041c367fc6ea3f93ff42f3ef001c795e3060c4254c072851e9fe400892801a61a4071dc2e86a02e4fd196bd063b41ca35e1070c41dbd62607276a66f66c071a41ced66d73212263e0738ca91abc19a4060bc1be8465586072c4547800da95205fd8a9836590e01d9ecb6a0403f00b506f91dd8ec5ad548818ff7b80628cc340071c82d41be307191ae018e8073a01b6f5bc060a994edcac1063ad9e91e5dd0017f0b217d7ed0b3071c06856e926b6063981c7c66606bf41ce6070a81db65ff06b7636685e65eb66507189cac3ed8ddaa01828071d18d41864229063918cc1caa061f8e62a063a9cfc7a51fd5f4f401bf84407ec17e0b2071bc6802c4fb16e41c29 0x113b070dc1c274684674660db8648041df5062bd3e01877073fc9881b2c076bc1c3446800864330419b8c864329050e5bdd6b9c067c767b21a810d96318040081e29001cf11331fe22146e63b0738c1cab062a41e41c30181dfd061f4196f6e62a9078dc1d67073fcaa9a801bee061d43b054f26f1375061c41cf94b74f8daecb6a076bf9da813750ac6b62e7b64e72b04aa0aa80070d41ced12f46a1fc061a81cbf08196b0758c1bea077e5b881879637062941d50994910dc2c1a8dde10ac3c829001fb061a41d01da4072f9390477d4b40c1870065881d6206fa42fc2bea77212817760f0004b44addec1cf87300ae135001ce912b0714e1633062841cbb4ea061a41cf1112c41c3a0c1cf7064d41b647c186bb864329051b50f51f40464061904a41c60072e4186b064f4dac1d3d43e06f901931471472001ce61f50618c4a049d18d8c0187e4e7061981cee06e075f9be12f81b10072881b25274701930081c3f070d51c1ba51c41cf443d061a8da800739418621211271261f612862f061f5398186506584cdc192d072fc03659101074d8e072801b2306c072d86c8d0fc1aa1780db843804036e1501072d81dc36d50e010fa00c85450767b21281181ced66db54c72b04fdaec85a050d5dfbb7f2d68154db62a04d007bc183e95db84a04cf4ba45ec00fa1e71e50fb1e900b8643041c73) (cond (Nat.blt j 28) 0x1ec9f87b072e7e1ec11fa0fed65804600b9823059cc197427c577076b0ea14f5ca2992e0ac1943c82b041d36d6ec94a04017223f062175101abf061954cc036a59014c192d071981af646106d88695965cc681063a01be706e8d7ad7a17a401712644ac7c1c6e078b538018e7530062bc1d3727a2c4062cc2e8ecc6087c4cfdef9dfd1f41ceb127067c40752ac5c418bafcb8629041bec4a44b2062bc1b64073a41cfb067bc1a295e601c16f2018b8073801c6b078a81ce64bd4a672e081beb06e9dcec19ec73001b16e72d1c18b7071a81e290638d4b018ab074cd2f030819ed0739c6062b52c006929d1e81ba94a1071ac016c16765cac2905071a01e27063854a818a9074c52e81de10719829d2844067ac19ff479872c10b052901bf3071861cb706c1001ce247b7764bb005a059458c8c95071901e23062f549818a5074b41cbf4b6070d0af51c11ccee51d11d4e47e2be7341828ced8ea51f7f6a1ca414e9062a01da495a873a041d31feb642905c981af70eb65380419e1008bd023516322d070fc1dfe072e81c2f46e062e148418a0251e5cbd1c11bd3e01db8070f51c47883062901d2e47a06be5c911c819e00da6538040388b41c3d077f01cb8070b51b818b64ff061f87096430805bb82a53d41db5070e91b82a036a5460132c0096512048d9eb86a06197086c13a043c0089c813a 0x11e62b4061f41e30072d41b0306aa81bed4e20628418b306006b2f237306e643981b041c01c56a81da506f00f0c01e32b21e4438072f81c7e0688c1df7071b9af8d77a00788e48186756a073fc02ae2b20612ac1e1436072e98dffb208641241bf362c061dc1cb556e1c8060ed0bc22c606fe41865401cfd568007806fcaa9ef5f8d2b81a3f0972108041a3c7326ae657a58d97856cc18ab964b82b041ce80768656dc86810638419a601b2ac1bb2aa1bc62700ba971041835da9e87b05d0f20ac1061bd0b41cb35660c4071cc19f8077b01c636b3743810b05db80077a0c43500a806d8a8c6d41e617b37b95392b7141d6f53d643972b04b8018a1073a41cbf943b82b05abc1de7075f46b0dc98812c4182636b94dc72a040725964b72b04025908c1071e96909066f41d79a5db94a057ec182f0608c3b590e0164db72a0402782763fa7a907a9c1dbd075bc1eaf062c29b71d281a6db94a04c981e277fe1f1070897d87c9cb85071d15fae5720ac1b94c82b055d019fb067f56c8014c4081009c0507a841d6f07ad1e8c18ed061c9e95db01cb0068a5dcc3ec3c4011fcc00c1a6900dca920400699c1bc9b06889b89d01ca727026f1a1077bc0372a581071cc1c71071bc1b23401aeb061c5df94fc36a59201343b6a5a0100da9540418f306394036994811ae702ac1c67067c11a8fc54a81c75)) (cond (Nat.blt j 31) (cond (Nat.blt j 30) 0x14e16214ad001d262ed0ee2ef221061954bc1cfb0c1c736ad070bdbe13dc1b6b063c41d78065d9ed1f9dfa5fa81a7e7ed7ee001d252ec0ed1fd2ee220061914b81cfa081c726ac070b9bdd3d81b6a063c12c01ba46a0075dc19757b36ed7e67e9069f5fb1fb402eb07490bb47fc3b13d41b69063bc18634af241d76065d1ec9f95f9dfa02062d5ab1bf5fac1a7c7ec00ba87f4bb01d231fe0eb5384f406da087b10779cb005432104196a074adf99ecc4ac186152b073dd2b41abe070fd53730fa069f01ab8b5c874a04021c85416f90087103041d67daecb5a0418730728d4ee5ca813e13f3078b5bf0c340064c41d622e52e4076d0b88b98b8c183b1b94a706cc41c3906dec18ad061c476a6076901d6c06688197e0b9743804db01de93f006a8443f10c20669419284a14aa074fc19bf6bf6be001d235f41d2ec1a724b97e26a9001c0307bbc19f1181d22001bc032e08c1078941e23067bc40748000be1f02bd2be2bf1f1060d52841b75061ac18a74ff073ac1ab206cac1c3357e631061cc193ca6b974a05aa41cfe201db3076e43f9e99ee6d9320ac10ec067898365236bb19681071e01a6d3b73e90788dbca8f6d8a81b62c81b0402b71ea2b62b91eb43f0738d980b4c1bfd62b636062855e0a3ea0a97218041da31c40619019356a300db654041db20e654b972a0402b30665212b1 0x121cf8193a73c341e610c05a30e80645640b043d0a0009a0cc81941865061ad2d9ad0196ca5db93a041ce16780619819ae074c54e6e4f20ac1320519320a040264065f9d26326007884cb95f818484b8074f81c2206ee9abc18fa074e1bfd7c40150c481737060b01efe064cc1860061981d3f6a2381f24b65c83b04b141af7273061844c019a96ae074b02d14d2e5320ec12fb363519430a04bf1d0e082c1068e81cb301723e328075e0ca8cb48f55e01d366b407db825d0c60106098192d060e81d396676b466e6aa171401c6d07d72ca43b82b04290c0688c3690c601a5dc74a076bb2d2816a5002dcc888dc1afb06dc018ac4a6643b82b04193b7a500c8902360b53202336ac06bbd3e82ec1d30064981833074c81d644f800db652041aea6ac0c1af8062a41b6b4a3068a93ee9b6dce810789c02332ff232401d2b6a97fc0ba181cd3e4cec1df4077c8032d91410bdb43c82b042ee56d0c681659431a041d39623063ec0248acb0f2e5cca41063e58858ac2ec1ca36a5002ad5988a41d3652795b821a059dc1c7f064d5a8c1bf36a4005075a802e5d4c100307b8400c1cf5003073d80081e6e003c4bc088cbc88901b3e061a14c81cfe181c3214187e1026646796bd7ed001d28064f4bbc3c0bb82884062e41867531073f45071d5abc021080c1070c1be419e30679d3e01b6c063c81ae3) (cond (Nat.blt j 32) 0x12f60bc00bd4fe400ee639741a0400ec07b006fdc86082c100ef06f57f801bc070e40068a01c6400ba41cab005a0ba54f403b7220006dd48401b61655f600ed16c001b41635f200b941dc00e0b9721090401b0371006bdf8401ae4b700ea94b800bb7bf002edac800ba3e8002e5b8000b86a700e903a994e0100e885dc00b04eb00ad818b9002c8dbc037e7a800acc187c002bc36e5420100de9600abc186500de1ae002ad723001de67b2002a0036e590100298036e548100dc418a4001de846b00dbc02994c81001f92005bd1a0016e5ef005b5de00066e5dbc027d227005a9dd0027c066d8d9c3ecd981e41cc1d41dcda01bf2301afb251d10a01df107cdc196c061e4187f06ef01cf6069941a3f53b061882994c20176f067881d6556d6670097532055b94e5d0681537210a055ad5e01ceab94c21b05d06082c1539410a04027336006f0f35ae33e07cbc19647e7075c13a1afdba61d0c4241075ac1d67064a41ca30b30a93e956600b9723042801d3c56d7610b54e0068ec1e35065d8006a27006b33d07cb15874320905391aed7f5cac1d6a075901926064903d4d203063901cb00db7218041af600ce09b84ecce89b41d666fa536060dc193e061ac1d6a6baa5dc64a0590f20ac17ba0064312054bc2075e54b575316478db88026a334066904dccd81d626f6532075981cbe075901be0 (cond (Nat.blt j 33) 0x10b27bd06d07013112c16312d0e40030bb0030790040e8005101d7d004075f80101a3b0030799800c3b40082800241abc0aa081a370655b6062e82d41be600806aec3843102d402594081070882ad2841be20a8079bdcb81aa6181d9b0770e507f07a15407bb81aae63e559077dc18b80b906f9000af441a38076005101d1906ae01aa47b50750e307d07807bb0306ab036e18e0159063a064a01df406ffc1bbf0b6441be14c00e107307d99306ff8006ad428c2ec2d58068b02ac1e6a7b2008081a2b242d401c3b81bbd0eb781ff9068b818b10b80a90778060a10a30600af0ab144077da1d3086c106906b0609828c1827cb95429040742a0295b79f06da0e060941824001f6d0e3073a81ea901a06a814f98c818ff064981bbc003a01bb70e507fcc1a280b2079881e2206b941a7f7e8063f81bb50039c1bb60e407fc81a27062a82c41e310bc0b80b5081e61078841ae4069f85e9f9c18fd06ee80078c01a43981bb50e307fc41a260b00a1068898a01e41f1862a0a3004c85cc01b3228008806c8ae401ae2ba007f86c0aec01fd1af2bf006b8b8c012b1fb523006b18cc06661ab627006a8197300fd84906bc01a6a9c875a0401a6da9e84b04012217c004845d803f1062d800ff0bc00fb81aa800fb81aab003e17b0017d06bb4017ca97dc2b0402fa0eb00be469002f816100f99fc803e6 0x40103686a4d962a0400d7256840152415fc015057d0050610eda4380401562c18b1005063066f8014284014190380015f063f00141882fc0102e000c4940106319f800c5069c00143d40143940143e40101eaa0074c2a0019306eac015139fb80101d3800407ea000c1fab00207eb0024d3122ce0b80b40b60a70b7078c97d81e70642c41a2e0c1ea2079881b5fa41abf0b906407d842e81977064f83ec1f3b06fec1a7c069e01828067b01f81b257e40b30a012513f16912e077c1fbc182b963c72b04bbc04072c2d81e700a9079b82942bc2d42d01a626680b90bc06e8c1f3f102f43c82fc38c19fc0fea538041a2f06fa803b694811ed07100b348142cc1a3f0b707e0b60b20799c18620f5079ac2882b02c41a940751201390c1b76bb2528147407900218b202c01a270b1068f42d41f139c2bd20b40730fe13a062fded01f680ac079ac29198c2f42941e690a00aa))))))

theorem ok : empty (outer blk 34 700 35 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 34 700 35 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1147 : CC8.value h 1147 = h 4 7 11 := CC8.value_turn h 4 7 11
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
        exists_eq_left, v292]
      cases h 1 2 4 <;> cases h 4 7 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1147]
      cases h 1 2 4 <;> cases h 4 7 11 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 11 12 13 <;> decide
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


-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2: part 2 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1
-- Credit: @ajghergich
-- Written by the Grok math desk (grok-bot). The CC8 resolution checker below is copied
-- unchanged from the merged proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H4.R1.H1.lean
-- (by fastnormal1); only the pins, the certificate stream and the final theorem are new,
-- and KEY, the offset of the clause store's keys, is 2048 (above this certificate's
-- clause count) instead of 262144, so each store lookup walks fewer trie levels.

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,false)],[(2475,false)],[(291,false),(3038,false)],[(291,true)],[(292,true)],[(1147,true)],[(3021,false)]]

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

def KEY : Nat := 2048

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
  (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x15772dc8241edb720906a72dda81a6cb74a061b2dd281a9db76a043b72a6010fdca980436990e010ad0feda98076badda81daec86a07fadc8241eb7210904261c8601eb8720907b21c8241dcfeb8a043721da010002e1c8c1864b72b059521cac1a9b865a040edcb70907fb6dc2410b001807f742ac2b0032ea1817900096543042801eaa56dd2c107b00a98330772a60e41741830b072a36cec10ca97680432a5460197a741a07b6cc8241519420a04025d0401a94b32b0432a50601001d032a59601072dca980905cca602c153b61cca41632a761ec1ca5d83b05e5c0549873a059661ce810a954180402a595010018c1bc1c01b80372e14100edb850457802e60cc1edcb83907fb6e0e4106e0018c18836a5960100b976405fb97320904021cc8c1e87320907e1cc8241732b80b07720c8241ed832090480ca54180436950601a5cb73a06976dce81dcbe87b07b6fe1ec178054a973a0695320ec1a54d83b076a7a1ec10edca58043fb69601000003f0402195260ec1742830b06ea60c2410002e1d0c1b873209059661d281657321a042a5946010032e596010db965807b72e6241fedb9890470032e1da010db876807b72e0241fedb809043fb72a01 (cond (Nat.blt j 2) 0x42841af176d928106d0a11ac1b15a5cae02c10001d080c1651720b0468c68595260ac1ed87429056284cd90ca651805000b97430533961a4458655ed974290596800074207042ffb61c824100ba7230402e1c981cad876a044a95642980b05906602c10ca64180592a5ca81a64b82b05c4c36e5da0165a974a059529cac117500edb9507b65d0241743982b04c55082810fedc6805969d0e810a7531804194c86010c6531805d4e60ac1c6d975a04065a964a0402a590814832e9960100ca644041fe98edcac1603290c6010ca63180690edcac143a972a0401d8c441c5dba4a0402e5c8c1731980b0510db9738044ec00087425052649872a06a6e1d2810a96438042a50c60106f032a75dac1ca9db8b07b5d95241db8ed7b0400984318043150c6011c3fb716010a306ec9db74a043b6a56010c94318050e61ca814553d403176dd281c5db84a0418e10edcac10036590e010ca64380767adda81a64b72b041a4006a2f72bae2c10ca8768040edafb8b07fb6a1e41fb872090552a1ca810036a1da0132ea1c824106700754a873a0432a19601ca8db7b0400987318059521cec194a873a07adcc42410da8658076a3adec101d90c4241431720b0426190e01 0x10a4243f6e9a0103e1d08241f874109050009741206a6dd0e811ea55a319420a0401360f21241212c014c40410053103043294c201103c296dd0e810f2c6dba5a04007ced74329059690c6814c3194420100b078f874329061d0c82410f3db9f87b05464c8281cadb94a06a4edcac1943b72b0432a4c60100943120400bf00974320432a50e01a94b82b046b94e508681ed74209042f71975d2c1000372a5411afedca9890772a60a411a009832180772a0ca41286c772550e411f3654a83b04021cc9411aa1f900c9650042e0285907600ca656041a07801b952a58e81a63b82b058c6602c10b800150c860106e0610a6421804319086010065423040190850100c6541057130102ea9ae1d28165a874a042ac007007317c443902831761d281202a402ea59c100dba64041dc036e580100974250480790fed96807b65c824107807a07b07c07d07e07f02996dd2c1062516320a05459082810a1742980b042882a5d0e010064310061d0c4241006fc6a01a7e1c842410a20a9721804000dcb73071b6dd28165cb74a043b719601000190c84107d54021c80c1ca9db7b0436dd060100db764072b6dda81cadb74a0772e08241741980b0590695c2b83a190ee0ac1)) (cond (Nat.blt j 4) 0x46c0f2f6edb872904261d0e012f62382a60954318047c0196a5adcec1276096431804258c86010c96318043f2a5601073865b74b06192dcec1225c5d864a072bfb6281ed863290402f36402e1cd8107927907b2e926b07e27107f0097530054c5c82c10ca531804f0087435042cfa1d0ca412260e5db9e87b046fb176e52811aa52e0ec1943b82b049b84e652dcc681731820b040659431a042d82b02d42c54650c281a93b82b05d0e082c1132001d028c5d02900a97b72b041948b8502ea5c82411f906300ba96506a6e1da81a96b74b048a4259086012221b01b9ed72109042b002ea514106b1750c9421804032591014c3fb726011a7163c64d72b0463372e10a41dcb870904c661c28154282a6e10e81005fc6803190c6011a81a7e7643290590e1cac1db8e76b06a6e19281007807887e3276e1a81edb842907b6e1c2410cb8438049007e3fb6e1e4100b870304317c1721b91bb17f1f1cadb86a040cadb84a0436e10e01139431870b0400ca964804884032a59010096541049bd9525cac11f026c0c542180432a54e011f400ca954043d4423b74c0a7430804010c4041005904c84bc70eb0ca65380596508681659743a06a52dcac10ac00ca944044a00 (cond (Nat.blt j 5) 0x1dbfe76a05455758038bbf72190a4132412e08cb4c881f4013f0bb3c03f2e901cafed6a04fc5d643a075939cac13b2e3f9ec1db8fe7b04032e1981cafdb6a0432d90e01edb64290400fd0fe1200ffc9db84a04a8832a10e0120bfc4c82b94e61ca81cafe76a042c0314c8201fe72109076139cac1c5d843a0400680c9543806152dcac1c9db85a0400fa20037298c10fb2ea2b460c37b6bddac100b6545072b6d9681a9db64a049ad300ba95504bb8d78000cba61040329948100ca654049bc032d958134e643b72b07b6fddac1c9db64a05900cb950065729928100ba957053a54b72b040003210205f1ab0db7438046d06d72b6dd6811a81ab0ca5438045b86b482362200b8388f7dd90ca41a98b72b048810f6dca81234483b50c6010e7edfba4a06ea7ddac1009d45f09d89dc8eccd2a1add2c1a6db74a04b882802842885d032590e010eda6580471429840954218048f09840688a42acac2572dd28122f0edc958043b714601c9db76a0403194481182e4ae59261ce81643982b05965cc681069ba98209040073ba9632904036e1d4148800b7205047e8000edb7507b6dcca4106a007320304261c8201631720b042618c601a86b73b0418ffb6dca4106e1f4 0x42f8194198d9cdb0041a4403ee1d4144cdfb67ee2c194da72a043b650e01004942550c2010be643710b07276dd68100b7103043b724e01fedb10904e33e1ac3650ca864806a36dda810eda858048fb7210906e9c84241edafb7b07b7edd68154da72a043b550e010061e4f218a81ba86219040b87210904b3024c84201436210a04cc24f298a8132aa62db1b043b69920100cf0c803a439c3a03c03a83b83b657190e810ea09531080594dc86c1103efee1c8641ba8721904c88c9c032032500fc3e1d0c641743821b04fe4fe84fcddcb821904fecdfc3b594601a97b82b04681965c868119c86e02c102a12dcac10b1134605e4de45e85ec38c026194013e817b36a2ef3e62b717c0542108045f0fc4e93b619524100d876004814ed7b7e1da812300ed6438047d9936dca81008ac6cd4e5c868117c06531080400fed76804ae49d461f0106e85e85e06f0294c42011250053102046a46ac6f001b61b2231b6e52810f700b84025908c100dba62045cc3fb69a011b2c5da94a046c0ea7a1d0c641004804844887d0ca848cc90ac8aec6bc5bc498250842011260601272ad0fedc880450fca65804ad84b41a84b81b04c04bd268acccc531640e4cafdb8a053))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x11e64e4009c91c89cc9d03ed3892f12ecbb9192ea60c641ba983290663294e81467654831b05d20c8681658321a0402614481097410804aa90e5460c828101d950ca4100743210426150e01ba9732906a16dd2c1175003210604150c42010e80712270fedc3804eb0da164ba1ff46d2604602624b04323322651e91019060ea537210a04cc371950a4138326a0bf005c4ebc2f8986ea60864132d014db7e82b0553432dd0e012652a5cb7d82b043a8a97b6084241539741a05d4e086c1a94b21b054e608681c6d875a045f83194c201741820b054e504281003b02bc3fa1da01fe821090404791a647b42b1eb1ec2ed179096310804d3bd16a09643080459c5c05f0ef8d00db725045f50dc842811a1edb2109047e618ec86c11a70ca86380426194e0107e07d0c5310806a56dcec1c5d863a04687b6190a411a4013edb721904591e36f0fc9658043e08803150c20195db74a055261ca810fed958041abae1c86410c32108041ab27fae281ba9621907fadc8641c3d962a04da8016a2ae12565db74a04adc494ab2172dd2811250edc85807236dda8106c43d3ed1ab1ac1ad3a627f1f7065643721b06e990c64100b72150483bc12e1ef33812f3371ae0c14c84201 (cond (Nat.blt j 8) 0x6532dce81065681e04eaa56dcac106f001989c0ed0ef88b0ecced8de82981a8ad4ad81a52c01acea4fa95a02d002dcc841009873607fb6cca4136a00dcb3305f072235409a12d4db52f5c13b13c784b4029cc94112d0ed95480481522381320ec96580419e5769ca81071139477c9eda8a051d44d00425329ce8100dca73044d48b1254a06b02ea0c8241765320904254c860195a873a06576a0e8146d12b46c004d81ac261506014fe06c0954108061532cec11220f40edc948043d253218e8194ca63a04223252d4624640041fe0c261906011fa46124a43a43f0035c4e5f007e4ee1905c82c15402dc80c1a63db2b07fb6c82410129d2f108fee1cca41ba87329050c50d802780fedc4804ff4ee771950e417c9b89beea59524126f361270006542705d948424148dd07d03b8fff136dce8137f0b10c9641804325486012ae4fbc9fed8a0474b00b00b14f8eb87329042c43e82d0ffeb732904315042013fe416320a0713658e811f20032a552012d518c8681211883cf63adda8146a95a872a0713618e81426ba863290509004310a01f1654720b05951c86c11f409854080451bb0c9541805951ccac11751ea854b73b04046747c46d00b87330402594481 0x12e237a3cd070072526d9eb84a049f93f8000ca7640772b9dac1dcafe7b07f9d952410048cb98aa42b55af9d950a41f76542905952dcac1654c72b04ac432e19201dcbe76b06ea79dac136d863b72b04a982618c201584dc02550c812b00cb54380436950e012753e5edb5429072b6e1681a9db85a04e88036d940152f531234daeb85a05a00fecb5043fb2a60100eca550470dc54380403719581dcfeb5a0773f9da81b54e72b0498c0c54e72b05532dca81260dcbfe7b0401204d50660ba0dca9480419d90bc0d952180403b729416003259501da9e76b077279dac100da942043f7252010fed9480773faea81d9eb65a07ae3ddac1feb6309052d367ae1681854b63b0432a15201013bc3b8ed8250c86010c432180410c842010065435079d950e41f76543905928bd41fd0dc2802f8bb8bbd3dcbc13c428950a35a1cedcac1098521804c354d12e2a16dcac10fca948042a93d9412b2fb0a20652293a14edcac10ca85380713614e812ad1ebd85e72b047ac7fc023200dcb63049fedb73906a62dcec1654b73b06a52dcec156b0cb652804032a50814ff0730602bec9db65a042a81d41f4700ee8ee436dc86013bb37f0073212042a81b802dcc9412b94b306e)) (cond (Nat.blt j 10) 0x4de88b4dece903658c6011a70e40780e8295f875aa3a500707707807a22b0d6d55e55e0d83ae990a410e6215f055a83a300fb88d42907803650c6010e437500d9644045375579d9eb86a04684e809880dc9eb8b07fae1ca410a90fec6580443e7ec64329048b42e403259181566016a4cdbae190a413e8019b4ecfb72e0a416225f327762166327863d491d0d3a0009e8ca8eb5766b0eb876804ec1880372a5a013f05f03f15fe3f26604e163a5e252f27a4713f533a2032dc86012a027462e4e2fe8742907a1d0824137a47f00feb8505084fe10e03fae9a0143427d438eba94290508004a3e8721090773a1da81626ba9e87b0437190e014a464cb72a043f7196010dc651804037194810d6421804294fac3fb59601eb9f87b04faf5bae528142a425018abb72e1e415a333662b33057d5bb0e137937b0e20ae37c33812e53433a0d1e0032dc8815d6b1784788bf8543b26452a4273e737e1d49ce000372ddc132aedc72090545a95be1bf0dca95804032a548133643623f5253774223e23790d9421804de4800dc985077279d2c1073fe74329079d88424137e09862180558949b21b5cac157727c3a127e27b27f27d003f72560100dc952046d03520379 (cond (Nat.blt j 11) 0x12f200eb87505bbc021cc9c10a467e0dc9658040372a40143ac9eb76a058e14b58e76badd6812772badec10681350e4caeb76a059a8ee862321656246275fa70372a0e016b67b2a2811ae23413a1fe94da63a05518c8281060008bc3f08c57d166225d7d4096ca73a04fc18f29ca81193c44897815329ca810dc943804ec25329ca812740ba276d9eb74a0402256721380dc9548045fe53718e8195ca72a043fb2520112b124ecfb76a0767b19681018987ac6888889d81c5ac8ef9ad19910890913d909527654309047f44d04c0500edca3056f02f12f94d59f5acc36695ed5e81a1eca8729046a57a0698dfc01b91ae5bb5bc00372a160134e0fa5f90a9a8cb76a057d17e84f58bcdfc5f079c010c40015e51b5b87310905aa95d045f91b50ea6200fec85805883b21cca4100369906010da6318045f86ca98f2cac117eedcb2090404b41ee4f53a12c3729960100dca92043b57b01f17a17baea50ca41622009543604dc4ead6fc990aa57acaa88b432d94e010dc653804ebfad950a41dcfeb6a076bae1a814400e75a30cdace9402550d010a65ba0a22a24322a3017e4dac30096432055f0b141ec1f01f88bd5f55f861a00eb00fcc8e82a4394794036a5481 0x1012fdad6a72e1a814bf49b9dac53b10a4685082a72d9281a9cb65a0436a50e010a95438046e8c89d842950860100dca5206972d928100032ea4416ec0cb97680402ea5d41a97b74b0402e9d0c1a76b74b046f1ce03fc02dd898100b972707b72dca41edcb62904ad16ac1946ec18c84201073210804cf401084081373064210804ea0a88598a90a98be8d1a61625643feeda542904036a14010fed85804773325cd50e98d4bb5abd999b959e8f84c90cedca879045a0c959ac1dd0899dcce0cd253218a812f70fdc8580469da8912630fed938064f618a8101ce11f83b5afc02e608415af01cad0ddcb5af51ed1f50ad5bc2d4ce8b9d8e58e000dca938042ad9d84983b01f99e1ab51e51e91ec1fc7e8be836550e0156c0964108064ea18a8123f0a766f28b883643720b059a99cd9bd9d42b8b950e59f0b021cac42c1edcb109061cb2c6c1679678673671d9eb75a059b85d8c9a53698a81a62cb1b04042493a872a059e18c19e58f4af04f41d450dc8658059cbae190641eb86219058f8bfc0662ec86219058f0bf400650073210046b4aac01c841412ef00b721305998bb4caeea5cc6411b3dcb21090773adda81dceb75a05bf06b437194a016f94f61f46ee)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x127c7b17350a43218049e08b032e552014ea098652804bec70bb2f07683ef00b872205995cf2a72dd6811721241277ab7b70632078c6ac288c941944f0c32695c872a04cdc8fb7b0618f2cac10f600aa088429836a552017a90fa9548042a5486012fe7a56e1ca811e30cb865804884708f384cc98c6880768235473146841e04c83fb692012e93618e812761b9cac11ea008f8500b06ca4c863a077239dac1008b51acbb86e72b041c47904a5886dc2c195cb62a04095cb72a06932dce811240fdca4807727ee2c106ab8fe76a06e579cac1461017a5ae032e50e0100ba9470436a794b872a0418001aa06676e7760fa9658042a594e01069a9fed8a04da41a4fac36f6722a5db74a04389e9dd019d837290e012ea72dd2816f4a4cb72a06972dd281596f4369086015818e532dca811c0369910177f0eb67adae876a054dc9fe8b051b549403fa1d411b742d1fc4d400d676964b72b056d54d908681a6cb84a042a54c6016a44250a532180441e9427428b84e72b0697610e8129dd0022a7f72281a5c843a07b7210a41013d90fd0cd3dc6acc95cb64a0511a90a94218043f729601386fddb0ff76a7ae2c1b94e72b047a86cb73fae6810fec958042d32539cac1 (cond (Nat.blt j 14) 0x1264d6ec94a049909a0072873e1f50e97bd0eb0ef0ed00bd028c842014ae13d0a4210804ef4a85bd018777cfadb89ee559c18350e16872bca3cb72a0439cad003728c810e400dca560403694d4100a5430040421179424edcb219050945061d50988883e6a7fae28117f061882890a65932cac10bb77273c78c16446e166962cb1b045980226edcb819058066964b82b06552e0ac1972b81b05373622e061d9e876a0590f2cac12d08003add901141838078a5dc64a0693658a814e58ae06c14620018f6a7adec127554a972a0400e607f308a08fc2c02bc8905a47c0aace5773f83f43e56e1d2810feb958065ae1d281eb9621905ca10e8000dcb75043e018233bb71c86417ab0b1fe87219065531cac1060e968372ffa2c17220bc0fdca38048d29531cac127f0a54308068f258a81430962b71b0405bc7ab4d3f032e592014e90065425048d88ec42a70f03722f70bf502f7b72dc641654b71b04032942766f1ee060b95d0182d1ef7f4b9e876a04789ef90e99ce952e0ac1654b82b042e5eed50651f00dca54804daccc45a2972dca81218f2dca810ae0da52180693718e81ebf876a053daeb65a0404ff76c6e92b07fa6247fe63563c17906336427a27b 0x15e37e62bd061cc02e1c84100972120439bb72dce410639c19216670cb921807b71d0a410b732180402e5ccc162c062c02a58860100b962107b71cca411791b6081872062a818ab00187212300b952107b72d4a4165bfc40bffe8720904ac1b063b418f196b873a042d927be5f24b143c005dc3f729a0100cba5006997212c10a6521804f17f1a1a5b874a0568588caa9ee29b1d0e81a5c743a0459870639c32e58e01653972b058e5c86810a6531804298c420177602596dd2c113b96b743a044ac4ec2a58c601520316420a040006542105ce55e418bc0a54318044d51f1ea40420006543304cd95061b25531cec10bc062e3fa1cca41061e6592e0ec10a30a96418044f43d8ad992dc868116a3210a541080693258e813ba963b82b040362728321a04021c84c13ff0a1592b1bd09cf61c84241c87210906e5c84241062c17d818af42b271061d83b61da017fc00973250418644bb42a6f40f9edc832904cef60fa0ac11b427300dc654044b4e989d03e863ec654973b06552dcec1654b83b0429c18a30618438c1f0187000dca420419c1f82d428c1fc29028406ae2bf2e61350f3136061d03dc800ca973041871ca9e87b0436a592010feca58055cfb27e1ec1)) (cond (Nat.blt j 16) 0x116c065a101a80b71c196146152f0ed9658065b6dd2810b246e641730b0658f6cac1873b20b050e800659c19680659b72e0ca41fedb8290419240ab342b00064cc196173f1f87bf1620b000752130401d884414707c7ec7f07f47f92c5ea0187f165063c98b522a74a30a5063c0584c0658819612f7063e018f7954b83b042e819320cb651804193b063e419380a6973b82b0429830a4063f049c7885ec6b2932d8e810a71802fe1310b30fd0dc541805532d8e8154cb73a0418f963443b0828c6881923064a03d8043c2a50a4631b80b041d40064b0192b46b064b82a594201063bc5ed95cc828117c43562f062fcb886e438938c98019231634364e5369761d281060cc1ec1f693658e81422436423963cb2b04a98073910192c177194cc6d0bd8cb45f8bc8af802950c8107100a54360598d3ad5adfe018680f0061e40009654504192406489984192d2ee2e22f31f75397a55fe5381bc7b617a2a31bd061ac18fb061c05f800649c02a5940106390a8418697347741139dfd02f7ae590a4196cb74a04af88d019292b61af2b7011bc1a45d46e018f61ac1018722b662533e0651afec9632907ae58ca412311ac00192506490ae83b41c01898890779063c5d9c0 (cond (Nat.blt j 17) 0x4183f065a189802a5d1810a9741805fe1ff72bfb66816ee6ed061f06b85bf2bfae68100d965204e84911bc05a818a27e2532c6d974a0765fa0ac1016f81825649821a056f14b0359042014fad6eb74a05bb12cc32dcc60100032e5c41cb7e82b07725cca415271818774f46e76e5edb8209040061d002a59101566061d13c4187c0628db81a91b8a52e1ce810ad7f9064cdb8c19340a973180400ea064d419c3b41931cadb95a043b41931065a0196f0680aa0627f66a0061e5fc0187f4754a8003b729201065c419a80edca6804032e948106680032e988100dcb930418287b90b100a965604192f39f8c58d9e19fc1966423fed7429058f41860063b41f108c2840371d0c1065f4197e065f1de81930064c7fb61ca41fed8329072f61da8100dc8710403720cc11432bd4b90bb064981962177964b73b0419350e0682f9f01df82d48969721d28122672e73e6270a9060f82bc0065b82a4196b06595fb16802adcb5df1573d0a765b743a042b02ac182101384032dd90132a1be062bd8f19c48802e9de98f52898fc021cc8414a8104ec2c402950d0152b060e0508196906599f9dab998800a91201b40ca570530065bd6a818750629c02b24ae0b0063ec193e 0x1749821a041861062f58e9d06810618818be062a02062e818bd062fc18e00638400b7310804318c4201171b65ce81001a220688c3f43c89b418b2063801a18a55e05729a6b743a04187f062a019b10638c186306399c8c18a2739821a056af1765ce810018b07e8cb9d74b0435018304c187bcb9d87b040628064e50e608681060b56969ae50e810609c4dfb6590a41639821a0717658e81003f2dd2015680a92643b2062999c09ec6067d03bc8fc8dcb9429048062c57e9884186824194186206084a2c2990420166f064c10660828112f57c63b941a04a0019eb061b0186d72877f625061d8197f56f063b4187d562061b95c1966086810019ed0e80bd23800cb97504e062a925f3a6b974a05fe418ee0a643180402990d01666060f0192a53c0649d5a849d5d18ee08681c5db63a0407331ba0db9648042e590e01060c819e7061d169418bc12a530062ee96e59281c5d964a043f2e960117bed96329072e7fa2c10ef0b9631805b800065f1fd03f7b6e58a41060f1fe82b019ba065c995c84281066e0197069fa03feda989041ec19e20646a706184196a0608418a1060cdafc18226a57e9062f4182857b12a5260fc6bc0018b1061b5417f00b9645041836))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x41929068915c848418fc061f43f2d9601063f81a3b7ab0b6a54b83b0419fe1bd00dba52041a652e8c5da64a0713698e8157700c541404f8158c186d577b8c510a0418bd061e002e081410018795b30a77fa762067a83069bc2cc3d818f9cadb96a041a6c067ec18eb065b81a67062b418f9060e5ce01a37736001962063f81d818b3dcb732905d9df063b82dc8420116b3818fa060c845b40cb065ac18ef063b00361c941066001a620638c406391795fd818a1067d86062b42d802729b5d2c11c1a60063865975d2c10638418a77f3061f819f30064312071765d281062a018ef0648fb65cca410649c18fea6b973a040068f84e43063f00065801d018e4065ec18e100186f072062e818407ee762062e418e2067ac193e06288187d06488187c2f4063a0010c80c1063a818bb0c2135063e1a0639818fc17d0018b63001d8e9c86813c03298d01061d0328c42017eba3b721a058ef176e8e815be0018f43cd4b1b5d0e810fcba68075d3a0ac10715b00018e17e2060e818e42ab0096537041838063bcd063ad969c868106385fe018e30639818e500196b5a006298a0689c18a8062a59842dc18b2066ed685e062a83c41869062e7b6d952410cba6380418bb (cond (Nat.blt j 20) 0x1a5b864a0419660cba538043f6e960173c53a872a05dbc18f6539cac1c5d943a040063d4bb02d0c8601561562564565067e692e1ce810655e606b00dba42043f6e920140bcdf00da94705dc8d85dedccdd916fd4cdd9f13654e81d95e72b04077f066a1d94c4241721980b056f8025d0d4133a141964064edd069b018f073ea6b873a0418ea33a0a632180419a5598e61ca810639df0638c000cba66040329d80176c7250edc76804329486017ecdc7210904506432180419b672f0760639802e591c1065f41930063d88941a62eb82109043edfb819a001c067b403299081065b8032d9181065bc32d0c601301a3d00dc87304f53a972a04196f00c8726041aaa0c532180418b600cb823041a763403295081069ba96e1ce810fdc548056c7a1cc4241062b87d36fa1da81065942b82f45c48f41aab0ef03b61c8641068c10ee1ca81a5b872a0418ac1019b1001a2e0a30658a96e5ca81062a832e95201069a8013e13f067a56b86943f00372a4c1061e41a27061ec196c067eb72a1ca41068c9dfc187b069f8187cedb8329042f0d3e25be1e04f4068a80150c5c1069b47d4187c4f14f2069dc1a78a9b965a041a74064d01a79068ac1a73a64b83b055c4196d 0x43f2552012a366a0a932180462890db9548042a4c42010a0631870b04eea56e18e81001b3ca4b963a041973a5b963a0419e90767a93b77bd7ba079078036e79dac1cb9d76b07136e4e8100fcb94064ee18a8193b821a05ea98861c2c16a77b523b00d86250765b9cac1cad865a045e83f295201001b3100ba8710402e1d90106b646d819b106ae81fc032dd8017be777173074ca9fe8b04ebc5064d4cb168968c1ad8a01d4a801d01fc1af60ab0a10ad06bbc1b280aa6342f3065b89e0416f06cc01af40eda54805ce6976dca81018845c58b8afc066a066d99c1f983067c81a277a00e7064dc1cc18f27311caec1861064ccfa4dfc196c6a56af06bc019fc17073653a0ac1002b819e10ca421804b7370c421080426084201068b0b87b6e086412e9065d4be01f02b465fa067d81af1065d8dd1ac313698a813f36fd729810a0698ae06c1dcb810904006bf3fb6e064106694ac406819019bb2b906e0cba4380418a606fa4b872a04196c064ed2e81cc196d067b44f01afd06b843b690e01726a4db72a040065c01c81aa1066fc192565b874a04de018ff339066f592e1ca81066f89636067b0186a061ace8c36e50e016a306bc8197f3a3061fdc9419e7)) (cond (Nat.blt j 22) 0x106cc003b6e0c106da0192f066c44e0600764310418b50ca743805c841a2bdca72190772dc8641068c81b3b06ab819ed067943b9f851c01a3a06ac01a690082a306e981ba00689c1a75068a0021d0cc1066d90f5efcbf019ef56e068c01b39ed84329041a3a061fb297612c10ea72706aa87c41a35068ca597612c100ca65005c990b01a63064ec19b4067c46ed94e60ac1067b018be0fc73406dc1fa01a7c066fc19780bc0a200fb802a594810a96528041b37068fc1d818a7db8e87b041921edb8739041923069cc03fb710167a069d81a7161b901a7a065a10c72a75d2c17314240a94308050c0192c7b2429870a072975d2c1063a0bfb2535cac10fc9438045081a660699019a63f47e60711e43f00c0063c418f2063cd694057e7fa063c82b4e9c2b994e1cac10ed032e35dac1240372e441dcb9549045fdc0688437f23ef0e9a5b943a042a06c029dfa1fd000b953080402a54c81536420a042801a381aa0183b17e394b862a05fb9598dfc187a643870b041a37068d419773e4ca6e74b04f95ed9fa46d03801fc2800065d1780dad7857897901afa06be41a7e0628d99c18b50638c02a5500167237737500d7325072e35cac1c95d72b043a02ab2a75cec1 (cond (Nat.blt j 23) 0x69d6dd2c11a95296b50712a506fd41c2c00edca404a94a981c252a72a806980aa418c01c840c17c1aec0689c1bfd06446c0a10657214307819a500dcb83049063b92d01bb3472a5cb84a041a2c069a01d772dc424106bf818fc06bd16c84d72b052811ec3b694e01061f7dd94ca41478062cd1da976d928106b9990edc6c106b9c0c76542905889eac1b6d162062bc1bac4aa42816467f72373da63c72b0588c4f4fe802a58d8106986932e4e813632bca4c873a042d002e4c8c100dc9610402d8c9c1165ed9f76b05aac80ed8658044063cd3d9ebbfb6c8641425863db2b04067e5fc95db72a050a908818e806d8bfb5c86414255e85e703b63ddac1ed8fb7b04037218c17b93fd5f600fd0becfa51e1de007e1068a41be706ebdff1fd41a2c7a000ed654059d50d10891d8f99536dca817277ba018edfd9294da9c991cddd0021c8541332730068f01bbe0ea965806a7b72281dc8721904606ed802e1c4c17e395c874a049affb6dc6417a0062a8ea418ac273189d01aa74af7b94b1962db1b05ea0006ef01bbd7e506dc0380ec4dbcdb84dce9c032e548106a9018a77b6c9d876a04dd293258a810372a60641139066c41b3ffdca989072a7722c1066c41aa2 0x100000003c1000001f04000013c1000005f0400001fc1000008f04000027c100000af04261d8601098762804261d8e01098764804261d96010098762040261d9010a98768042e61da010c98768043661da0100765410400001bc10b7421805d96dd2c1a98b74b0403b72c4100ba9850772ea6241edba9890402dd514100754270426108601a98b75b053a4032a61412f330197b065f0197d06c841b73069bc197e2b30708c1c3a401a7a3fa063f9cc019b5064bc19366ba00da96105106e91ae8ce019397694bf06df81a32fed732904193a06e900371ccc106db48068eda9d0c9aa5ab01be16b9a94c73b06932e0e8172c06391e6e80eda9480402e0c8c16b2a9db65a04bc50e03aa55201641b1e01db418ea062f818bf062d5abd2e12f52e92edeec000a97600432e9da014e0)))))

theorem ok : empty (outer blk 24 700 25 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 24 700 25 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1147 : CC8.value h 1147 = h 4 7 11 := CC8.value_turn h 4 7 11
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · revert x0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert x1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert x2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v291, v564]
      cases h 0 1 2 <;> cases h 1 2 3 <;> cases h 2 3 4 <;> decide
    · revert x3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021, v3294, v3567]
      cases h 11 12 13 <;> cases h 12 13 14 <;> cases h 13 14 15 <;> decide
    · revert x4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert x4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert x5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert x6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> cases h 4 7 11 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1147]
      cases h 1 2 4 <;> cases h 4 7 11 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 11 12 13 <;> decide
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_case2Proof
