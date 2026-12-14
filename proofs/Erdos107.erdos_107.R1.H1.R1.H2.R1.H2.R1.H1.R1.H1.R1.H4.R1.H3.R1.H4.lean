import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1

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
  ∀ h : C, packet h → h 6 7 8 = false → h 7 8 9 = false →
  h 5 6 7 = true → h 8 9 10 = true →
  ¬ (h 12 13 14 = true ∧ h 10 11 12 = true) →
  ¬ (h 12 13 14 = true) →
  ¬ (h 6 9 11 = true) →
  ¬ (h 9 11 12 = true ∧ h 2 3 4 = true) →
  ¬ (h 9 11 12 = true) →
  h 11 13 14 = true →
  ¬ (h 1 2 3 = true ∧ h 13 14 15 = true) →
  ¬ (h 1 2 3 = true) →
  ¬ (h 9 10 11 = true) →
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
  ∀ h : C, packet h → h 6 7 8 = false → h 7 8 9 = false →
  h 5 6 7 = true → h 8 9 10 = true →
  ¬ (h 12 13 14 = true ∧ h 10 11 12 = true) →
  ¬ (h 12 13 14 = true) →
  ¬ (h 6 9 11 = true) →
  ¬ (h 9 11 12 = true ∧ h 2 3 4 = true) →
  ¬ (h 9 11 12 = true) →
  h 11 13 14 = true →
  ¬ (h 1 2 3 = true ∧ h 13 14 15 = true) →
  ¬ (h 1 2 3 = true) →
  ¬ (h 9 10 11 = true) →
  ¬ (h 13 14 15 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H4 := by
  intro p1 p2 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 d9
  by_cases c0 : g 13 14 15 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 d9 c0
  exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 d9 c0

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1


namespace OMACombCase1


-- Machine-checked case refutation. The case split (the parent reduction) is by `fastnormal1`. The checking
-- framework (CC8: premise codes, mask resolution, trie database, token stream) is copied unchanged from
-- the merged sibling proofs by `fastnormal1`; only the pins, the certificate blocks and the final
-- assembly differ. The certificate was found with CaDiCaL (LRAT output) and re-encoded as linear
-- resolution chains.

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,true)],[(291,false),(3567,false)],[(291,false)],[(2475,false)],[(3567,true)]]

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
  (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x459028c3eea1e011c1b72e58c641b96dc3b041d8c420116dedc3109045ba5cb0c6c116f009cc7cc69c7d49c86a05e89a829803261cc11670fdc8580459c3f720a011301310a40a97208042a5c860100987230401d880017fb7188241686e85e06f87805f4616200c6327046b859e61318ec11b1179286cc6d06d8b1bb30d3d14215318ac1854c63b054077175170172009985e87a09948f45ec5b551731261b51b91bb17800edc65044904980320c841346b002a1cd0112600c7323046b06b43e049a6131cec11ae16a1710fd984806ea3196c11b116a16d0a8753804b532761b061530cac10a85328042a615201985d63b04023816d16c22f2371c69c4f448a61f14ec113400c5323044d44d82cc1d94ca0113713907905421080469951d8ca811a7008c859c8a48c43ec5f84d40371914117a0764308045e3b710c24112b0089c7808b82d8520022922722d22022c2242261bd1bf162009863305f5130e90b4b9fdc6a06e1f71ac1ba8dc6b043ee612010b30fb8728042a18ca01c987429043fa61f10ac1c632109041d0842010f9c98421907b71086410fb842806e1b712c1ba8dc4b06e1370ec10a86438044b429401fa1f11f912f0e30761660f7163162007e44b44b87c07e03f725e0100c972304a0b707e16607316a0f416c0a87318044f801cc844113f972c61b07b71c86411600fe0fdc758045903ec598150c8201754c63b040103f72620100fdc94041b8017a1ec1ea1bd1eb1211e316e12a12b12c12d0b712e12f07fedc976907b7258241edc961907b7258e41edc964907b725964100dc96506eb25ca81bac973a06eb25d281bac975a05cca586c1128873961b041a21e594e810e1edc653906e9f192c1bac654a06e9f196c15aeb18ca81ba4c63b06e9718ec1ba7c63b043f40294c9810a73108046e63210904c86582c1dc9e63b06eb24ca81006b83f429484201742961b05d4a586c10b10a87528061d258ec1875964b0429d0c6010a7543805950c4241005f02e8690293718c8641729630a061e58ca810a872080401221681a012e13216a17a1301790b517f4c1bcf5120be0bf06b78e0e807c07db87dc3b0403710d4100dc63506e5b712c1ba7dc4b043f719201b8fdc6a061e590e81c643219043ee1d2010a7432807261d0e41003d44ec5cc5c848448c5c42a05a82cc18bb661da41bad983a07260c86410ae00ed965043fae8a01bad982a04bba8dc3b042a0c82010ac00a832604928b00c98750725cc86412c2cc1c43f65ce013365fb1ac137b18c86410700fdc6380400f11631620e507813ac98762907261d8641c987609041f81fd05eea30cac16470a70076320042a419fb58c86410a821080403718d81982c61b0419400e71390bb0e913013807707849407c47261d9241c987639043fae9e01493500318c8c15829d8ca01ba7dc6b0524d65428828585c00e00ed1320670b41291310700710750feba08043fb65e0106606b00dc972041af661d8e4106606500c987107b721da410fdc84805eedc321906e930cac1987c32b06eb0c82810a8721804c06e987c43b0661f18ec100c432307b718c241edc6319041d90ca01217630a07b7190e4106c06d427631a042a1d0a01003ec3c83e81f400000fc13d149351900c732104188190c9d842810fdc7280418c197b718424100edc7504192ea3192c1842c61b07b5cc82410650a98428066135cec10650a8432804007c0a90ee07e000002f043901bc2cc3b000002fc10fed9880661f71ac1d98764907661d8641d9876090403b7254100dc982043fb656010feba88072ea1da410feba38072e8c86410feba58043fae920100dc63706e9370ec1987dc3b040290c9810a8732804c9d90681327651a04c85d82c1edc641907b71946410a421080661f192c1ba5c64b06ea7196c1987c65b042a1d0e010a87548050c9d86c1542761b042950ca010a954280655358ec100506d00eba910400c1fc03ae58c10110760feb988040441fc19f6ea5da4100f07400dcba20403c1c80372e08100f07000dcb720403c1b80372d48100f06c00dcb420403c1a80372cc8100e7803fb6d0100c703fb6ea0100a683fb6e201008603fb6de01006583fb6d601004503fb6d20100000037c1443fb6ce0100730036a59c10074c032a59c10066802ea59c100420036ea44100000033c144032ea4410034c036e58c100000027c1243b6e62010054003261841003400325d84100628032e58c100438dcb98769040000008f045000005f07b72e5a410000001bc10c02e61841004140261d94100000007c1000000f040261d8c1 (cond (Nat.blt j 2) 0x69d7192c100c8320048dbb7208641842961b043f721e010a842080480a854280615258ec10754328050ca586c106c87c943a07727992c100ff508c98d50a582c107b87c954a07727996c100f8cea90a109cffccf44804ac4b88ec6bcd9c1f41f8307c008732604c80284bf803e14263a832d3a633a3fd4251ad36507b07d1261271280e712912a2392ef2f02e722f0fe12c1b81b906e446ec6f0d17100c632004c90c94c9c2b95329527631a041b801d0808106410c90c98dc818c3b25d314ec11ed1ee2663740710bd542630b0404203353343f73ff2ea16b3201ab2ff0064321040190c8c12fc98c642a040190c181975c43b04c39048db42e955003213fa3b53ac32f37a32e3f137c3f90fd1a10fe22d2bb1ac1af1b033900fba84042e81847ec02a5c8810fba728043e616a5ca811a906b06d0f60f71b22bf1ff0fdc958043e83b43ecae5ca87d63b06e1358ec1a85d63b058542148420130484cf478771b952c107e339527641a07950c86410e34c029cc801381d950e01973c41b0439c2e7b71952410873108043d0ced4c5902c108753180403e63e53683662fb3bd2a633b98c743a041d81e7990c8641331dc7e64b05222a1f26543219048f25d7192c10a97528041e9d4b186c11a32ea0750b200bcccf8ed4ca485d902810ef0a97328043b03b403bb33d3a12ef2f03b23ba33b27c16d17017100c63250612a5ca8116c0a10772bc3280f60f70a20f90fb0e5954c63b042a5d0a01101803e0c8885d942812240fb94c732a043fc49cc9c79049079828c4ec03b42bb2e833637a3b33343ab076274427651a04c80c90c941caa319528132ae65421904c9c4de631d528107edc7e65b043f9907e742c61b04ae402b43ad32f3683ac3a42e232d0a50b00b31342ec0fba838072a0c864100a9832042a82ac2b01ac2b86cc6f86f41a83f70c2010fdc32806a1f70ec122ba84dc3b06a1770ec100c630204cb18c6810ee008432604018c8441edc62190470651acec32109042d82b42a5cc60132c731a0403b1cd412ee6c2b02b43fb1d6010e10b90ad0ea0bd0691ac12100de8de4abcbe8dc469098f25c842417c69869c210842012a30fdc74804698018c4041753c743219042a5d0e010cb805901d90420106800da4dc4a9cbcb25d0864112d2e00a798c643a0421d08201ed64219050c9946c10602ba087320804214c82012bd97c654a0488dd4f18ac1542610b048882a5d4e010875428065d7592c100d909e0cecb90d8c890c084320804998ac8284c0a534f2b00e92b598c653a050442c402fc3612682763602753382e12e30e82a00fba8480402a610817c1801843eea02010610621712281fe1676d60640650665d8235719a8c320a05c6540872108043a65cb106c11680e72660e623b0a60f3084310804b0064322048f0aa01dc21d0ca0107a437651a069d318ec1543761b04a883ee9d2010ba7c5ee5d718ec1532610b0429d4ca0100c9c0310c841432610b043f710a017bb7104241278326410a04032a2312e53293212ac23f00edca5043fb68a0100dca22040328c8410fba328043f724e0100c932304025cc9810a92610fba8280402a608810fba858043fb6a201a87dc6b044c07986f84983f72520113000dca82043fb69e0100dca72052421760b04025d0901389a6eb194e81701949061974c63b069d718ec1321640b043ee9d601edc6409044da5f190e8117c64321090402232e5dc6e43b047b390c8424106d1ed97c642a047b801fe1ff2e1504b960b697c632a0504802e81fd26a2ae1fc2bf2e71b11b20043213041d908601edc6429048d2ea7192c1a85c64b0421d086010a94328042a50860108543280418a5d30cac10fd97480420a9284848bc02b31f165321090794c8424194c653a0771b94ec1edc6509066318ca81321650b0401e81e92ab2340be00c7326041bc1fc21d4ca010f697c652a0441750af0ff975d63b0771f98ec1542f838002a522e94c632a041ec6b133d244022e2721e02a22a622ccb96309072e58ca41cba963906e5b10ec1b96c53b046941c86a01cf2e590e41cb96539042a590a0185a964a042a594a0187a965a050858c2c1521630b04215086010875218041ae5d70cac10a9754804027a2702642741af2712790ad 0x14f14a8dc6e64b0429d902014ec4a442cba7fe6b0479d3a8d00fe64504d393811d8b0fdc81804e81c730a06a31cc6810ba810804053d56256d57a57b4fc4b157357c4febafdc7a06ebf726813b40afbafdc6a04efae9ff92c12a84e447b4e14794211bdfe43219052fc321cca01739640a05ce590681dc7e43b052c91a0031cc081a8c732a068b1cc681bac732a042ea086012ff821c30b042e884201014995a54f13ad5ad5a95893b498c9b89c439039439839c590e84e90e94e9c7174a3c972a069325ca81a8c972a045c89902909a0e98e9d29c025cc9410097425052b91acfbcef51a418cfc8eac052056353647a52b56556453c4e73a137f37e37d37c37b12123d26826b26c26d0feda58040372948123c23d07c23e23f3a13a407117a4b426e0624a23253bf4ab00c6326061ce582c13a33ea46446e78a00987550439cee04c44c04bc806923006a3a716a22d127a7c954a0550a586c112408052e4725343763740a84218061258ca8133a3aa3a9a7c932a04ea8052a46e4bb5303710e107c0ae131014d94a54dd2e91b54bcdc4dd0ed03b8dc0dbcdb8eb92b002a1d401009752104997b7254a413a037a3e13ac43a40c749632a046754963b05d5258ac14a92ff4a23a13a00fba528069724ca813a0012c54991900325d40136e33d0fba508047a5c730a0695318ac127d2f8379012b29725d2810097545043ee95201367012a10a9cc681379061364013d50e52993eccf03d8586eb250e810f7014813a13cd3e5290cf84e48b51cccf0cecce8ce088878c890aa81a2a130cac1069a85c32b04fa87c65b0461e412f1a8729631a05ca5906813723713fd469a8c752a041f88e820670721ae013b11f50c13c8ccd1cc6d81b8cb01c08f428c3b44e09a82ac3bc04eb4f142f333331369260a8c932a042a54ca01368edc953904d96a3254a81759632a05486582c1278012b93c539109d3c91d53cd3a90a0cacca47ac7b07b47b87bccc4cd0cbccb87d87e41b01b44a07190caa1f0cac11b3605850fccd9ca594681749653a046d46e550c84241013b12fd3b51c108d394ca61e59528132700976430401d9500132732432343f43300a8742041c4cb46dccb8cc4cc06e870723693254e810e10128d2e51a91e13a0ff52fcc90c8cc807807ac7b8184188efc1e81ec1f10d41e4d00c6542044d8cb43f7152011a70fba428043ee90e0100dc53504de29321ca8100a84300693194e8100c532204ed019f994c86413b484c953a042d404774ba4a24ad43e3f14b32f33b306e06f32b06d1a12f82f707042942d2f60714280740750760772f42f21b41bf1e21e31e45d8505f46f89904c6a325d281a84c92b06a325d681a85c92b047daa1f24ec1a87c64b06a325ce81a8c643a044f4390bd4ca0ca45a4031cc80116500c752404ca5842813bc469cb186c11ac0ba2f7190a029d50a01edc954905d5324ec1bac953a047b9407e0e917c70280047c4a22e20a10fba8c954a0428804644a747a4a943942b4a83be4a068b94b90e81b71d3f62e378fd418418818c190b80be0b88b84afc1946843fb6920100dca42043fb68e0100dca3204f90ce8c9402a1c881729610a042b4ebae9f70ec12e72e9a32c61b045f6eb260e812bebac643a046a8188b80cd4f9c031cc8812e000dc73504ba849cab0827c1b726a007432405d5324ac13ef875963b045a94ca586c1e65320905d3254e8106f0119d1d11d4ead1b4ab00325d48100c974204ab8ab4ab290b186c10e62e53782bf2ea00a753004bf81902bdd7250e81065010ad1c1184fc91bce9519cab0aacd9c03724d4100c932204ca5946813ba2a7329641a04ee3b7258a41329621a043ac030c854100c931204024c8441edc9219049f4ad49fc9fb7261da4113d16816b16c16d872961b06a1f18ac126f0a72108047a89b6e9f18ac1ba8c92b04db48880261cd412e812c16e324832961b0402a1d001a7c654a069f261281a74c62b069f261681)) (cond (Nat.blt j 4) 0x406be6690e3439dc4e63b069320ca81bac832a068b20c6811723b76c5e10870c2c101a89b81afda9dac99f1ae9b857d9ae0ee4ee8eec8f08f48e88ec5f85fcfa0fa4f90f9c1e05a13e93e53e13dc9f6ebfb5a811681345b64701271352402ea18812a200a8761044d08a93fc616413d088904bc69040d0c005f26b41aa065fe63219050ba131cca8116b00842020428c06b96b86aa6b76746b05ee3b13bc3bf4ef4f127500c984204d2244f9709b920a44f34f13bf3e02312322332340fb0756c1c0d8802e9d10142940dedc93090427468c79df57a5725241b82e34a361506b019c1ab0eb4ee0eec7ee1725d2810ba8408042ea10e014e1258c281849650a0402150081849653a047d96b4fe1d524c2c11af0623c05202781f20fd01a84c932a042e9086010fa4fd1ef01a9da9998d6f59e59fd380e80eaceb92f87d13a48fa1d258ac10734e24be164165dc93219048e93d403258dc11ef5f21a7a8c653a0466402e9d501091c01d53dc5ec0548732a045c02ea152011e8018e99d96d0ddce98e9c4f04f42e8eb0bc4fb8788067c66f62e5b3675007432604380029d0c414b74b54b44b34b2229edc742905d2594a814ee167742960b046a92a3b7194a4153c53417a2a5a74d63b06e9358ec132b0ba7408042e9082011dd324c281a4c932a04024c80414e0edc9209050f47d8537d3bf1f81b3a7c953a0499c05a36652204be5654bc749210a050e88a07cc2e9d52013793bb4371af00c95360498c062b63b66866963066a57f6615ee0f14a417f0f20af7c0329d04134de56d55b10e43982a5902012f65b11fd5694f1ba9fe6b04cf02a82e1cca010f10e6a73c41b040329cc415390ee27c3f50f2dc9e43b04c6590281b8fdc7a06e324ca8182c931a043ee08601017f98f58f18b96fd88d5c98d120e44764751f90e537a060442c4fb88a82c8032608811ff0b21a90b637cedc94390461a62ed32432653a829630a050a58c2810ba820806a3250a81017dd7f189d8d58b42f51c51c11bd1b82f8d0ba874804e3e91694ad4b1226a54c63b044090cc3dca908ac8b0062463256862a46c4b246a4a24a187c932a05288062887c542a042e950a0142ebf71681017f96b58b58b15898916cc2e9d0a0127607946746646546446352107e0c87428042ea1ca010ba8738042ea1d60113c872960b047912987a52c03a11fda1ea0661f8a7c832a047db72398ec1a7c854a051cb723996c100dc855050842dc84201271edc543906df150a81016fd7f17917bd7e95f97f96814cd7f57d49a01ac2950e0026190c11324384350a506453c52a4f2522874961b044c08ccef8a6e9f190e8117d4214a40ba731805dba8fe6b040321cc81424561686d48da8f21ca81fe64109042e8c8201327410a0405735f35e45f25ea42e4f812742c46a4e823d06042d42b42a525843961b0610e582c1edc843904d0ba7218042e9c820100ba724046a885d0c2811ea0a100c8722069721ca8100a5212053cd49d0c68143e0ba7528042a10fc0329d4411b72381b6e654209046d005b55bb5645e322e44ff02a29f210a811af016cd3dd6e4fe8bf06d07fc6b86d8883723992c1a7c943a043f71ce010ba732805cf210a81015f56896b56e96f16ed4f93c56cc18cfd0025d84c13f63f53f40630610605c7bafdc8a053e52bd2fd0c43b91987c47e50850d10c8df6eb21d68137d0ba53280697190e81a5c743a047cc7d005b35a65355b45b54ea5ac5371ff009874704fb029d0860117f0a7420804fb4facfa05b802ea1d010ba842804032a1c4100a87430528c3f720e0133d00c9832045bc2ea0ca010f8149d02f3b71d0e413ee85c742a047e0fc02ea14a010fe0fa0f02e60762ea015e12f15f8efc5e4792a3250e8117a015995ad5d968d69149549d6952e95f0b30efc2e8d2b5 (cond (Nat.blt j 5) 0x101df1fe9e91cbc321d420175a960a043f69d60100c8752040329d5810bf0c87538056e08f08f4321d4a0152a861a042dc2e948201b4ca52a069765ce810b16301280ca7328042d02d5cea5868166142a527310a04329d0a0152b431960b045d088c07ae7ac7e97ba6fe7e87e00b76780b862407b79884aa95a43f6a1e0110014c84c132a0ee0ff341e832a14a0101ea1f95ed9ea9f91be9ef1dac1dc2cd9d02d18815957fd8f57f8db0dec3a8a981f42a59520107bedca959057ecbb02dd4ca01009853704e90a0ca87280432a1d201b7ca85a0432a0ca0137a13700da853076a3996c1da8e63b04037215c11589cfd86e56e0ea90a46e86ec077d7b87b77af6ed7626ad0075320049889e01a41b81abb72a16410ee07057c00e65450588c2f8fc82ece982f0e96d3214a813a307642401dd9e91e81ecdcd5ea9ec9ba01f01f42859882897b97b57b0da57ad7a9559aa01f889542740b833a62b1828c290294298916a12d0ac0ad0ae0af17f72843d0b00b10b3a4c983a06931d4e810b22715f35f44235f50e100e653504bcd5c87cd5d82e82e44a0bbe93214a8162e0b65fd0b501dcde95eb5b8c180187b729d6410a96538043911f0bbc077c7ab7a272d6e07aa6a01fd5e307d1c46f3bac873a0401cc84c14a53661b301dd5de5ea1e9daf5ca9dfd9f47e94c178d789785780b36a6315eb36b5ec56a00a85260402a0c8014a226e2a347656c3775ed0af3764731a301dc9dd9e95ae9df1c9de901e01d59e87dd4b57816fd6f96f4800a7522046ecd8588e1e590a81879652a056b8018c84c14bd12a5ac4226ae5635e862a46e1393673681e01af01d8ddc5db5e81ca1ad5dddc89dfd9d47c81a41a81b98bc1bd6e96e56e00372604100dc8650558402a1d4811e50fc875805580a4ab26c27600fba54043ed4ca01b5c983a06d721ce8133b62167b5bd101a29720ca81072c8fba3a057b49cd888073a76c6aa6fd7740601c824c48f0fb521805789533333101cd9d91bd5d81dcdce1dc9da9bedaa1c759a07954d94dc6ec6f05b1eedc860904021d80c17d8801816ad6a96a6ebf6628163b72a5a41dcae98b07b729ca41edca74907b729da410a96328042a590e0132a961a046987e63b05cdcae63b05ab8bb5ca32a05ac14aa586811c072673473073a7637616ed6eb67876230d457c9257c57b6380a85b1d97fe6b04c84bfed321ca81b5c872a042d0842010b52108041dd4a9d86810fda528069765d281da5e64b056b8ddc4c17996c406fc72a7267307396bb66e738edc861904021d84c162c1a94fa4fb17f1a06ab00ca87607b7218e4100876330403b6a5415e200dc98604ba15a83f7296010fdca28043f728e010fdca48043942a09283f6952010660ff4369798ec10a44fa26b57a2e93806e66f16ec6fc72972b72272a6606a76ad4242a62a41e843242e4234252a72a51e94334311e11b2bafed9a046caebfb1a815605612bf5625645b816f0e00a30695fe17b0c87438040321d081a5c874a06eb21d2810f167a3af0ba43280403290c41a4d983a069321ce8198732190478158958d59138901630bd472281e08fc3e8af55fc4cc1955b965c4674168547210a042e95020101bf18c9bd06fa1d658ac1501d48420123e852961b053829f214a81edc85390406f56f66ee16913d007421304f2b327d235a7c753a0509d4c6810a1366427310a07994c424101addb89bbdbc5ac9ba19cdbc05e54d57985e14a44dd4a94e035700065323048bcf801a09dc901aa9bb5bbdad5b81ac1b999c59fd9adbb98905dd4cd4d85d949cac97904d54a149905b3ba7d63b04029cc90153a831960b046454e803fa59412aabafe98a04a9c8a41883271987e65b04ee48b0066a63c13063e0ba 0x4ec99499c56061a89d95a0fed0803ee1d6010962108055e12d56f0fec1863464b87c64b058d0dc16a18e11b0f916c40063cc18a7063d4182a063d018ec062ec187772b24183428036a11c12bb69086415ef42f731732734767426060edfe14a9df1da9ad5fd8fc1dfd8c0182073800a9426053813f188539c02a5c8014ba4e076d4e26ab0018a0062d818ee0628818f00609418e7063bc187200fdc8404d8d2acd912c83f60ca017e42377241d08ce3d999067f67e4bb0ac0a80be1be62862962a18036ea041060b1fe8036a0dc17fe3b1eda3219061325ce8123d7cec1799cadcb85a8ec818326ac56b3aa72c3b34715ba7314f45b73ae4b10018e7061e5ff8186b062bc18e0272ea592413fd623624625629edc942904b6fd218fd79d6a17a59bd0b50bea1f252c1625309b4eccfdc9bc59818373e85673ed495bc0061d418e3063901867062ac18e5062f1fe82ccce5284ce92a1eec8b9bef2ea58a41009762305bd6ea7b1ac1ba9dc6b072ea59641638cba9609059c19bd2b01f41e42bc6c86c46c06bcc989d89e4cd401d9080123823342a5fa2aa0043211057ddbf97e82d42a50c60108743180480b22a142142364fb0ea07fd7f5ddc880d84ea56984b09c03f69d201da7e65b040061edfb418ae062c818b6062a418af062dc18b80a66696684a50760720a81ab1aa1a91a87ae1a6605c43fa8ca0100eda370419976154726ec6f21ff66c10bf49b48c08aca894fc2baa1318ac10fda848040062b418a9062c418b306291fa018aa060dc1835062c9bbdbb82a5946017ff6ec26b5e2dc9ec6b05ba85a1db514999c02a5950112500a96440459de951ac7e1b99b95116866063f47c06d06907f17f5ab6ed3ac3776f05ef3b82753b92dfdd8dcdbdbc6e1f18ec17bb67015ab4dcdd2a58a8184c972a055e4dd6e9f256c143257b0018a9060b1ef0ae90aa586814753e54776e8bac954a048c0dac2e1d0a014766fe661733075430805bad1bd6d40061fc187b0609c18a51461df92a1f256c15655a65f324fecfb2a17252c15b052c3665e53f5371001868062841824062881834061e5edc18227b6061e0187c0a961080401884001cb9620905cb9ac9accc996912adaa1899da5da03f660e010fd982805ef018d5f54f95fd2959c158818a12a58a8185a962a048f9e998c5aa01a14912aee365ca814a41c4c612a58e8106f4bf4b45a97e54aa2324ab4acb96c54b052e52b550b186c1ed97549072e5952415305f501fd0186a061b97f57ad7b5de11c1dc92f9dd7b65d0e415ee53c87a964a040060ec186b060dc18707f3061c5e99fc41868ed3210906e5b4cac10a962080476a16a22f56775f572f7387377ad51ee55c19852cc03b718c1623084911a578800618818667a17285b86bacb965090765f98ec10bf5ea0fd9758056bd6e14dc00619c1868060e5df4183f7ea5f95f8435183f72a20142367e6a022c6b621a960a043f6086582c16b36b536d6b62f80fba21804aac0060a01834060e4183d0618c183a7787e70f500dca95040372a1416793f767a67cb9ca86a04032a088100ca85204032a1c810b21a082a961a05287a962a056ec3c455a10b85328056a6e329d68175a963a0407bb0b82108053eee329ca8172a961a0407f07f6060c8182006091fe1ed41833060a818317681216e200eda6504485c9c3843ec2d19a59a8fa19ad9b03883f02803f729e01edca9490438839c3a1bd01a1874321d5201277680321d5015d7c89dda0c85328043f29d60185a963a043f6a1601eda87690432a1d6010bbedca84907b72a1a41cafd98a04308450c0ea0e40fa16a01fedce49908d5185cd8073806089db99c4ab82f4006085ea839402d4c9010e2b5c842a04ef44883295020154a963a0552a58a8100b5434057a6d72612813e7))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x1064b0182f727062d91b09ec8c81e89d0efc6e86d55a07f46dc882df6a16810019bf066f419a2066c019a4065cc18f4066d819be06595f27179fe88d07f1fe49ddfe09d95d43f5fdc9e15edd415f15f8efc029d8901272b7ca32a0492785aa322da7fe6b04036a1c0118b8018332e1278b7da52a04037295c1dafe65a048913ed7d47d16a436a1d2013b83313b97b662700197b063ac19ad57526a00ca870048b499c6b82a1d4601060a81928cad875a046b401d484410075321046b86c00066b819ac065cc19a1065d419b0064c8193a064e019a70639419af3902623dfac895fa89a1fa0026184c13f57e827d060f87c036a1ca0116e2611a81a90628c6aeeb21ca8126d26e46226f270edca219046ec032948010fdc52804706080b8c6b43063fd79c18fd987e64b040065e4197f064c019a77e17e00c84328043150ca012f1766128124ed1ff0ef800668c18b91e02bc4e700196806598197406684192d065e819a3064ac1925062e01923dafdc9a05ee8fa1ef5ef1eed4e003f72901233dca87690402a1d8c1165604b9bfc8d59905a45b0592d329ca8116026072f061cd0a49ded721d28116f3e57be063c82d50ca01063c8db952a5ce81001974065c0197a065e41960065ac1971063f1d41ec9eb5085c84183959b70580276d00193c065e01979065a8193f063ec196f065cc19703d57b1420720062e19edeb0183869b0ff5a913f63e267060a1eb5ce818620618de8ae5b0c6c1166729728565136132617e4d0696bc0818796f31276616a47fc061e1c91c8c0065d8196d065dc1968064f418f9064e818ac065841971064a4196e2651657287275641351313537af3fe6fe062d99e5ea818366190fd5a706099eadce175f831ddd5fc3ee14a0113c63b7700f977f269984321907290c86410fda4380403b69141ed4321906e5b50ec1b87d43b06e1750ec1188942a58c201061b57d00065981962065ac196c063b8193d064c81963063b018a17a43f36f3062ad9b98b5fede803c03bddfc1835060d9dd55e19c72ea58641cb96109055cc1815d03dc0258c50122087a963a043c04f8018c40c15ad57f5a2ed973190418b25ab062bc0064a0187a1336f66f5532123237233ca32109043d03f68ca0100eda35040065841960064dc193b060801d884201232e588641001921063b8193c0649018e0064f81935064f41873062f818f012c6ef6ee52b0fc0f822c7ed7703a40a70a007b6b607707f07e07d009760304a4720637707713e46625697666e40e16fe061f17f98fd5949677678679062b189850f9062a0c8168821c39080003b18d41d97ec3b059999f80064c018d7896ea61318ac100186c6705b90018b6064b4186b6e957e5bf06284183857b060d43b5a85e900064cc1935064d018b50639c186a064b1f91bd82e42e0025d8cc1734736182a5d060157d5e0b8d974a0401d08441060d418a6ed9721904183067b6e857600192d064bc192e06499ef9bc1cbc3f6616010b20b14634c18a05ed98c654a044060b81830061f14c57d8021d09816380ba060ac182c0fd972805ab10b97c00060fc18bc56908754380455ba985c64b055a15942e150e012b65f992c1001923063f018a5062dc183a0043215050e58d018706606f4859640a04186c532641b0616590a81edc4319043ee1420156466e525560b8d975a054c365f90ec152d632001830063ec187c060c418f3061a5d814cc186642d5314305615e55b052f62d52d00187d0638418ab063ec18f9063c8182f063e818306dc519cc3a5ab1aad3a02e42d43ac7b8d7f136f4b77313702644be3973139c3f610a01197e96ed7f1a895bd4889bcecd18020619ca8dcf94c50a85e50ad4bd0b96fd0b178c0062a418f7061ec18bf063c0187d72f461 (cond (Nat.blt j 8) 0x1068841ae806af41a6c06b8c1925249d14f4192426400ba844051e0192613d432861b041921009860305086182c10bb061a10a1d4281061b42c8025d40c1edc950904006b881ab5069a01abb063fcc8418fe063f418fc063e9d2c18620c2cc2dc18266002e151012720618c193707c7755b177e0ae4ff6bb001ae0069b81abb06b881ab3067dc1a6806b841a6606ae418fc2418606d09109418fe063e898819ed2818fd2332ff37a37b063e418f85bf6ff6b47214ee6b63ee3250e810a95438046e8f00b8326056881e12fcaa99f0a912d8183f77a75a964a05d52582c12a5328540a04dc94c8372a0a01535001ab806ad81aab0699819ef068e81ab1069881a6006ae53063d818f223a06796ccb186c1063ccdc44ad3fc18f06802ea1501531532861b054814ea58681246cc1a2b6f36a87636aab5c943a06df250e812b40b531080402dcc9813750043103052c5d06582c166d528741a052988f8006ab01a7f06a941aa706ab81a32069a419e30699149dec073f03f10639cd9418e80639818e407d0a1b8c974a048f0192177665d0e586c14a1528431a041d54a8db8fc2d75d0a81d74e63b04006a981a79066f41a28069fc1aa70638c7e4b9418e21fa3600609418e133f062fc5b000c840c1f63210905ee1950842417ae421960b04010840c1e64210905f883f019fa6ec541960b059d5384ae08e880ba85380402150c4107543180418f647722d76729d0e582c1974f63b04ac86dcaf97b054b8c465001a78066bc1a6b067f81a71062d47ac19f22ef062cccc418e82eb7e0062d0cc9eb018b1062c09c1fe0985ef1327d543960b0559c32950601218430a05cc81d94a9fdc2851840069d01a6f069d819fc069d41a67066ac1a6d067e818af062c018ee46f22573f74a963a04cb018b124a3b73b8062b04e58ac18ab2cc207e8021084816fd0b842180549818e106389485d82c1b8ca74a0418e13275790dca858047d9fb82e1486017b1214f40069b01a6d068fc1a65067d019f20668c19f80629cc9418aaedc63290418a7063951987f1cdadd318ec10b742180401d509c1062892c001d50dc1060b448818a41ba2be061fd2e87b8c975a048bc8f8fa43060d4ca8fa0c062a6d325ce81001a3706990197b068f41a66067f0187d12a066c418b4062d53c4f9818b63bd064ec2d508601b5dc84a040068d01a3a0698819eb061f418bb061f17e4187a53153200975250439c182f009872706d72a12811fc5674f3001a30068d819bf067dc19e9065d019fa061e0bd9354e9018af501e98dc03fb2541061e517be5f4061d9f90a3bf1e466e062cc96e73201e300b432406d35d4a81b4c932a05bf2d3254e81fe9321905785ea088b5d7a4ec13edbafed7a040066d81a27068b419ba066e0186e008754204eda16a586816ef7ba061b4186b1ac4f7b8c954a046b02e10ca013bf1ba4a3428751a050a144281751960b040068b419ff0658c1a25066d019e2067a418672e5061a1790186600edc9305ed4fe5091098706290e9d7a818a500fedc607b27f9ac118182a42b5fc06637022e6231d3b8ff6df550a81bafed5a0755398ec1001a21067f41a26067e019ad067f8193c066ec183f3ff5e95ea47d477060f8ff90850e81861420061fcaf8a9c3a4fcce84187e7af0618c69c19321792bf2e006406306236c5ff061dce7675f80b74328048a6df255281b7ca54a0402550dc1dcae65b056a8cca8e63b043fb29e01a7c532a0539b71798ec1061b6df7152817fc1a7c54e63b04fbaebfb16810019f9067ac19f1064bc19a0060c8fc96f16f51c0fc56dd1d1cb3d90c864100a432104372a1e013f7dcaf64b06df290a8100192946d3752fb5e42fa5e57260019ed067a419f2064a019a3067b019a52730b52f84b406594926800c653507194c864100d65350418ac7eeba8d65b06e3fb1a812f47b4c98521906e1758ec10770019e1066d419e5063fc19200678819ea1a1cb9651906e5b716c10065300041932edc530904192f7b10019bd066dc18fb06087727f9ac123a32a23600ae8200300feda1041a400669019a6066c819bf063d819e1066e019e0065d41841809cdfe1fe9ff02949e08d8317a 0x41bb206ef52e419e4b4d982a0552a5ca81066b81aa4213b1bbc006fcc1beb06ca41b7406bc41a78069c01aeb0669c19bd001be906ef41bed06fa81b2806fc81969065f401d8c00106ba42a1cc20106ba819ba06bb0006e981be74a71a406d982275068806b41af906bf81afb001b7f3f2066a5786eb721681001b6f06fb41bb306fa41be706e941ba306c881bec06df42a81b2c4c1b6006d8802a1d10106bf828001d90c0106bc1c8818d24c2a41b220678ccaca986321906e58c864106a942a18c20106b9419a000c643506d3718e811fc06cbad76612811a942206cc09a8031951414a63e706cdaeb71968106cdd6d41b39001be206dc81bb806eb01bbc06ee41af706ea01bbe06f841b7a322ec98769041aae47806abc1937065a8196b062b81ae506ae2ebfb2681986c32b041ab80a86208041ab9fec6209041abfb4dc62a051f8006cf41bbb06dac1ba106ee81af006cfc1bb406e941bb506ec93badc98a0661fb1ac1481af80e006ca3a61d0a41e9874390661fb12c10669419ae2f6281afe06ac81ab3ec43219041a7106ad91b32e190e41ec6431904193d00a8644042a19060170193dec64109066130c6c10a8410804006b881ba906bd8ac98641907b19086410a8642804006cb41ba906e9c1b7a06e941ba006cac1b3106ac01ba806afba61d924170032ea04107206b9819bd066fdcf419e00678419e20678c1e175ab067f94856b07fdaedef819693918403990d4106bb801950cc106bb819e6327421a042a150e015aeb5c973a07f99086415ae0b53208054dd90a81538642a0419610a985380419f5854961b04c9d50681001b7606abc1b7106c881aa106de4196f4bf3c19f906b8819fa069d41a2377877d069f7f990c641fe6430907f99082410743108056aed7190a810065423046437763528631a05dc02a614a01067a1d8819ea763001b7106dbc1b6206a981af906dc01b6806bcc18819ad066b019aa066a419a7141ab006b901a76352d8663e06ae52066cc19b44a2066d41933064dc4064fc4b42d508201069d11fbf98c4241001b6e06cfc1b6506bb81b6d06be019aa066a7a61d8e410076322041ab4066bc19b00669419eb0699dd0669018f206b801ed9e1bcd29214e586c1e9853090401d48481217530a07f9948641474b4c652a050a0006d8c1b3606d841b6506bb41a79069e81b3c06bbc1ae506b9c1a6c06d93a61d864106ae4197c1b606680197b065eba61d824100e9875041aa13fc974e63b041aa9b5c974a04197f06aa819a106aac7950f41aad0fa1e6a4c973a0419211230b432080437290a013ff00a5422050aa14681542861b041ab0064841aae851960b061d6586c1327510a04006cd81b3506bec506cb4fa772bfa6c1fe9876904006cc41b2406ca8196b065a58a58ac19200669c006ca403fb704116e001b2706c84a8003fb194116b16c001aff0698c1ab206c941ae0065a4e8c19673e5065a1b901965062061a02e4524acc2ededc2f1784197c065f6e31d5281065f4df98d5dfc4b2e371d28113674c932a04ae8186a001b2306ca81ab006ca41afb06c841ab4068fc19637818640b56fb32d46c46d06594dfcf8419623e30dca5480449818213bf1241670ca754804197f1642f14f446d062a0f8c1877b4ca32a04186d3e9001aa606c941af706ac01a3b06bf51d55ddf9daf1a061802c5bdc193f062b156f64a72ac06584decef4193e00ca85104b009843504026109416e657920f94395ccc580197813f13eb4c752a0519c56fa083d418a2001af806c841ab9068d8bcc19f6b4dc82a04af8aa8c953a04186e6a700b9d14b3bafec7a04006bb41a3106bcc1933065a8196b2b8065b0db56bc3ed8906001a7b06be81aec06bc81afb068c0f451cc1934060d4299bb018a129bad1f0bc4193526d060f08d4193626c3703b2064c80261d14100c9840053940321d001061e0ba819ed067b84d04cd0f5bc03dc372a1201eca8769044060f17f418655a9753960b048614c281001a7306bc81ae406ba81a7d068a1aa47060b41f9b90192c061e40261d5c16e2473278064a8ed02d1c882d83fb1d2010feca480419650b7a4c752a059df1d798ec1060f4006bb41aec06bac1abe06b901ae9068881a75069bc192513f5330649819236a928427553e6b92f31722f0081a635bb4bf064b40)) (cond (Nat.blt j 10) 0x4fb41964ba9c62b042a484201306c81afc06bec1afa06be41a7d070801aed53906ef018a03b10c7210805b817ac025c840106ba81b3e53d53e061fc025d050100c73240402dcc90100b7424041afe06dfd88019f713b664728068b54b01be8062bc1a7d0629c18b3228b7d842a04ad818ac77d06fb018a9d84e63b041f03fb61e01441e003721c010679818a8323062800072d81c3a071981ca7072d01c60072b41beb070e01cb5071c41c6a07d0fd06bc1fac69c1af106bbc186c06bb81aec1301a106fd4fe819f0067c419f206f8d506251644f801ab5578064dd8c09e81c2d3260a81ba8c62b05fac1cc9b81b3006de5f061dc1af50762e0a59468106da6d320ca8106fe97dc1bff6ae06bd41b22523069d03721d2010dc8548049d818a80a8540805ffc706ee81837069d45061b9abd6c4186f0708c197c5b4216d761798ec1852c61b06df614a81001cab072a41c3506f801c7c072881caa0718c1c66070b41ae306b981aee17cb4c632a057bd3ec18a287c953a04183106b881abf06fa018667fa06f06ebafed8a0418b27a23fe06ba01978776875c63b041bfb001ca6070d81c77072901bad071f41bbb070a01ca5481a29069b41b43b41abf37306af4da81ae106f941bf106fb81ae906ba819ec069a01a6c0c206c941a7406e841bfa13f060b400728c1ca5070d41c7606eb01bba071ac1c29071f01ca4070ac1c27441a6c06c0ec06af01ae006f90da41bf006fb41ae806ba41a67067ac1a6b853960b041bf57ad7ae06bcc3f85bc1abe7b9066fc19e006ec402a1500117b3e70a843180402150c81068905c81aba2355e65ee1718ec106bc1dc459852109048b9eb01af5009542504182527a137065b88d01ae574a852a05abc8764001c20071e81c7c071b41c7306ec41c62070881c7b06ff81bed06adc1bbb06accd801be706f901abf067881aeb06ad41ab20f61670a95218048b5285c932a041abab7c854a05d9c025d49c122e06fb0a74a932a05ff83729d20106599cf41abd6a8001c7506fe41c71071981c73070ec1c2506ea81c6c06ff41c7406fddc0bc06abdea819b0066c419b2066d8ebc1ba273a06ab06b45981aae06aac3bc5801bb4008542704d06b8d486182c1201d50860122e06ba84cd1e13d8025d09c17370dca75805c86582c15b406da81abf63d7362f36a1874932b06e9f252c16bb001c3d071a01ba106fb81c320718c1aa5069844f418221c92205b136ea718ec106aec2e94860154a932a05ce85840071a01c6606fe01c39070fc1c6406fc81b7d06fa81c23070801c6706688f0af06a841a3d1397fe06a801a7e068901ba70699d4a81a355e222cb4c972a055218ca8100543240615258ac1008754006d3260e811fc06af81b265a7854d63b06eb2616810608c1aa1ba8c63b043fb6160106e9952a0ca81d87e63b054fed361ca8153d7f8001b6e06ef01bf506dbc1c39070e81bf006fa81be806d841c31181b7906bc81afb06be81af9068a41a01ba906d9c19c1bad06e881baf06bf52c8906e901ba506db07b9c062ec1ba7067c9d06eb019fc0fe9848041afe06eb419fc00fed940419fc06b9c19fe074bad984a0472bc06de819febae985a05f539628281bac06d8490698c006ebc1c3506da41c2c070d01bb706da81b3c06f941bed06fc01bfb06dd04883cc3cba61d8a4100fea95042ac1e819e206bac1b2807906e981a01b3806ea01b6506706106006dec1aec06bd92acc9d8868106df01b7d1e65018b306dfc19ea541ba4067d01b6206bdc1ba6067d419f6067e261718ec1067e12193cc19fe1f5067a8190454a872a06d365ce81729320526001c2d070b81bbe06eb81c25066f41b23067ec19e706161a06bd41b39531547610a040070b01b6106d801c2b06eb81bf20708c1bb4641b7406dd81b7906df81ba0066ec1b2106e89d2e2101b3777c427610a041a3b0bcb54c63b040070a41c2806cf81bb90094320041a261f186c1932c61b0650b186c142a871a06eb7252810fea428053fe93b24e81001c2006e801b3506cd01bff06fdc1bb606ec01b6806da81b6d06dc81b74478c9872190402a1c90106b8c02a1cc8100a97360419ab06bc42a4c82010097321041b2306c941ae1101b7006ca06dc0321514127e3152a1ce815ea001baf06ddc1bf606fdc1ba7 (cond (Nat.blt j 11) 0x1072b181e3642c31b050066d81c717b9987c54b041bf806daf2610c64100dc545041bf51f4b86dc5b06ea3716c1ba7d64b041af25ee1b70ec106da81b6006d9c1c31378fec321904306ba81cb8064d49cf26150e41072d41932280073901d33075881d3b073981cf2075841cfd073e1706ce81b7e1a9070ac1c631af1b1071d01ca1c98754905d6a1928106ed81a6f7790b9623d84ec3b06d7610a81001d2e074ec1d3d074f01cf8071c41d39074cc1d37073841d36073cc1ceb073b52071d01c7306fe01b791a40709c1bf506cd41c61066ac19ed2c1ae632eb65d281b5d974a04c071f8f80b1719508641007542205cac1827bad975a040072e41d280739c1d37074d8c06dcc5f81bf7071d89072a5ca41cab072b40072e01d27074d81cec073981ce4071a81d32072e81d2f071ac1d352c1b7217d070801bf606cb81c7507296d7719281badc64a041c393b9071dc1c380668b2618c641cb86519041b2d54a863a042a19520106fb05b6ebb1968107285c841ca3072940072c01cff072f81d2e074b4306da85d41bef071b41a37c642109041c32071f00074b01cb0072f01cfd074a81d28070cc1c61073c81cae0748c1d2b1a61f7071ac3cc5cc1b6306d941b6606d9cfc09901dc3071dc1a352a9265071d01c31070f01bb506dbc1ba3061801c2f068f81b7006ee0aa01a69070e41aee06dc41a6c070f818fb6f273c76173ea7c942a042f1fd5fb01ba3063ec18fc001d2a072b81cba073ec1d28072a81d29070f81c3f074841cb4072b01d43c45c41b64060fc1b6206d841b601a41f5071a4a06ac01c7e2391f3241c2b070b41c37070f04071c8021d0c01071cc1b6a0097435041c752e206d9c1aea1eb6251f21ea1f01ec1ee001cab0749c1ca7072dc1cf8074941d26072a41cfe070f060ee16e06d84183c070a01c2a070d01c391c1aad23606d8018f8063dc1c66071ec18ae1a11f206cfc19418e406291d0721f806d881b3d06da41b6a06dac1ae9063d9fa83070b01b7b63406d9bf994c6411bc623063f81aec062b8183e6b81ea060880073d81d24072ac1cfc1f606d801b3e06cf48b01b7c060e5cd02dd0c601fe6543904bfc18fb001d20072c81cf3074881ca6072881ca4070dc1d21073e4206aa08c45f07b41c610e916906ce818018bf061fd87681f306cf41b3c3ff071dc18f4071d41836064e4196106b906801b7c1a706da46a1d941c6a76306eac18f61aa001d21072941cfd072c41cf2073fc1cf8072a41ce70728c1c36070a01d2006c0e816806cec183606ce4dcdd9c1b3806cdc5ec7b01c60060dc1b79071dc193806b901c7206b94182a258881c6a06d881c6d1a00097537041a3d070b54806841b605e37696f2a5c973a044a1952a841a044071cc8d41c710a9843805c8a106582c1729001ca3068ece80025d0dc11bb001cf7072a41cea073e41cf8073c01c7b070b81ca1070e03805801b3306dc41b6f06406cc5cfc1c6f06cc8f987a81b2f071841b3b06e881bfc07098663e063f01c2b0d6f018f61ab081bfe06db589c6e86a80073a41cef073dc1b3106cc07fc1b6f727731001c7fb5c632a06d725ca8106dc40073c81cf4073941ceb071d81ca4071f01c29073cc2ec4ec1b2e070cc1c3c06df41bf7070841b2c06cd9ce81b6c06adc1ab806da9f071a92062c418aa3fe065d41b2d06ca81ab000ed633045b818e71829d89835b64f300b5424048f86cc18e406d981b7e06fdc1b69001cf1071d41cef073881ce8071cc1c26073c01b2a06ca41b2716b1bc070c14a9cc68106d94a06cc1ce5b8a97250e811bd063841bf406dec1b66001c72071b81cee071c01cbf071f81ce5072a41c23072901ced13506ca01c2d070d81b77169063881b23ba8e63b041b3d06c941b2f064c80261cdc106d901b625701661b7061a43729ca0106c901b2272e063d59a5cb0191af418bd0b006ff6d761ca815ad18dbc5ee95324ec100754330437294a0106cf94aa0c68106fad7ed7d00071b41c7b073913aed761d2816f306cedbf400738c1c73072d01ca9073881c65072e81c77071a41bf8071f82a84a81879 0x41ceb0748c1b7d5b106bac1cec072e898803661d41401a66136072c8f06fe0d06ad9e84021cc9017a12dadd2d17d9a801cbc0085326041aa006cad3b8fb969c1bb706b802a89802b0206d941b6e5e606bb54880076d81df5075f803725c416bf06b8ad371ca81241e3fb1c8641070a363b1d68107495d5318ac106a901ae806dfc214c420106d9f25d4c641001df6077d41dec077801df0074ac1ded076b81cbf073801cae06dfc1ba006e841ced06e881b6b6b806aec306e8c0077d41da7074a81df4077ac1def060077b01dad06fb01cbe072fc1cad073c92b81c77073d41c72073b01ba006f8c1cee06e84f851f9dd95d41b6a07481adc1aba0708ad365ca81001ded074a067ae06f852b08ac0077c81df10749c1daa072cc1caa072ac1d3d1e46b43b6001de7077a01df00768c1df1076b01def077ac1d26076a41cba073c81b6c5a0072ec1cb2072a56941d2806bd41be80749c4187072b0dfc906efc8a52a9eb01caa074f078dacced40077981de7077bc1da2077c01da0601dab6c1db6077b81dea074941da8072e41cf106dace57f06db01b7053f0a96508058b01cb90729c8bc1b393fe074981af306f981cbd074942e1d520100b8752053d959c2e1d060100b87440402e9d581067c88acb072947378081bb822206fa128dab1e94eb81ca31bc001d7f077801db30778ce941bb60afb5da84a065d3086c156cedc210906e5b70ac1001de40778c1dba076f81d7a072b81c7c0ab073a01a747b606db42a979d1a400778c1db9381de2341da9075841dbd073e01d77075f81b3f22306dadebdee82ea1c6017ba7bb223074c41bbe063d87901cbb879651a041cbd072f920a1074cffb19464107d3f04ffb96ec3b0403b10d410753208059d2e5bb12c106ee99d01bbb7bcc64320904288ec819acd54ec3b056f4ec9eb00081db96fc003076c5be80081d65073d40074e01da7075981db6076c81d68076bc1ceb076b41db5073d42ac1bf206eb87f41c76071fc2192cc1d2b074a41d25071801bbc22b06ee41cff4b7073f81cb2001db5074dc1d7b076981d65073a41d7f076bc1dac076c42a81bf11fc4f506eb41cf40765318058a4fb0fabb714c6411ec986c53b040075dc1d79074c41db1074cc1db0076881d61074d41da80758c1daa073981da7076ac1d69075b02981bed1f8073c1707497261d4e4107488d071fb261d4a4106cd4af819a006013e073981ce5071853bc1ba7cb86539041b2a3bd3be07f00a8654053f818b606dcd9530cac1ec65439057af2614c641072841c3b075310804194789106e900218c981068cfb58c424106e94ed50f81ba66696ad6ae74a862a06d3614a81069c850fe001cb8072e429d94e0100a765404ec81a72001d72076841d39076801cb6075e01d33075e81d3107606ef47a01b794459c1c7a987c52b041c7777b7148641070d3617b0ec15d8070d01b640a8653807194c8241001d61075b01cff075c81d2d075d01cb0075c41d75075e41d2b074d81d7a075ec1d3307006dcc1bb71e2071901c7c1e81ea301860072b41c33072c81cb14bb141b33984c32b041c71582a18c60106dd019f9070d41b7743b070d18ec1b6657dc975429041859ec187267a0f117a204f80073e41d68075dc1d2d073cc1d32075cc1cfb075c01cf7072b01d2f075d81d27201b01bb31be071846dc1cae072b41b6f163072d9f904fc6cc03661081061bc03fb25016ab3fa3310fed848041b621ab5f46b9064cb86219046d82066e01cbb52a071c04e01b71635139175719d59d800758c1d220729c1d71074a81d7206706eb86e41c335ea072f45d18d06dc4e06db61fb1ac1001cf2074d81d61075c01d69073d01d26072941cf0075bc1d2006506da01bac1b7070e41c711bd1bf072881c30070a12c01ca7072bc30dc6308041c6c06c9c6a4e941cb71ab5ac070a0fd06b0fd41ce11ad0738dd841ce5001cf0074a41d36074fc1d6e073c81cfe075941d200759c1ca3073b81d6d06306d981baa1b5070dc1c6f1bb1e5061072941ca4070801a2100dc646046f01c7f)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x5bd4007ed5bd4007ed81fb5079d40220068b8007aed18c007ccc1bf4001fa9064ec007eac1fa7cb965290401fa06880007ad41ebe001f2d06fdc007e981fa2cb9642904007af81d950a01007cc19fe001eae0a9832804007c941bea001f7b538001eb7075bc01ed1e1001f6707c8d8dc007df17c8007df419e5001f7e07c8b2e1d8641001f7cca8761904007de81f79078e8007dc3b7254641001f6eedc751904007db01ee2001f6e07da96ac007a9c01d94501001f68edc94190401ba0ba841804007bb58ec007d8c1eb8001f6507d872e590641001f6907da261d90641001f3eedc931904007cac6bfaea4c641001f3aedc731904007b841be4001f3707980007c801ee1cba631904007cdc1f3307398007ccc6a80079bc6a0007cc58ec007cbf2e50c6410068819ea001e3d0a9821804007ad01ce7001f2a06ed0007bcc1eb4cba621904007ca81f265f2001e630765218040079887a80079841f230788c007983b24c8641001e3e07bff2e4c8641001e3c077800078ec1f250609c0078e801cc8541001e3877b001e37074b80078d81866001e35077900078d01dbb001e3307afee98c8641001e3107bd8cd00078c0018c8541001e2e779001e2d06de00078b3f94c8641001e2a9853219040078a3d94c8641001e26068d0007895480007890014c8541001e22727001e210053211040077fc1974001dfe079cf2d0c8641001dfcc943219040077e81b22001df9075b80077e3150c8641001df67543219040077d01afe001df35bb001df206fdc0077c588001260ba8708040079fc1e3b5fb001eb43f0001eb557b001eb6078eb2e1d8241001eb4ca8760904007ac81eb1075cc00fc0ba850804007a981bf9001ea807a9199000778401d94101003d9fe40076c42a610201001e280a97408040079f41bb6001e7f079ef2e590241001e7a076880079f01e7806fe00079df2e50c241001e76076a80078fc1e20cba6109040079d81e72533001e72edc5109040076b41d944201001e6e06db00079b41c22001e6bcb93109040079ca61cc4241001dfbcb43109040077df2d484241001da2500076841cba001da0071a40075fdd4c84241001d7d06eb80075f01b7c001d7bc432109040075e41b76001d78065d40075dc00c841c1001d753ba001e39078d41dbf0aa077e81e25078f81e3f075d01df5074a01d6006ee81f57b81b285b106eec1bbf074801cf727f06e801b7e06f20fec1c2c06f881daa06ef41aa406d84a81cdbfb190e41073b44a89e8026109c1081ba806da41cab1235f4001e3c078eccac1e33075c41dbc077c81d26073d01ce0074ef71bf8ec1074c81d3dfe32109041b7d06fb448365f8cac1001e32078b81e38078dc1dea078bc1d6d076e01df3077f828c1d3f07606ed01bb80685a9675074841d22073c07d170c198e070bc1d354f10087534041cb9072d01d2e070941bbd42345ee1cb81bac06be13dc1af9001e36078d41e2c078c01df1077f01e2d076d81d6b077b82841cf5073d81cf7073b89d81cef073e5ab88941da14bc073c93e01abf6f80084324056e8fe41bed06bd9e8c9c09d9cb01ab632752613377ad97e65b041aee06ee81bf8064f765798ec1b4d952a04337b7b3735548210a048900078c01e2f074dc1e27073c002a6148185a984a056d00326154177f068f488654b186c1074dc0078a81dbd078ac1df5078881d60076ac1e21078941de6077c41d81a41ba706eac1cf4073d41ce3069c197ab07089eb0606e841ba206ed40194c0c106fe01d210875308041bafb96c32b041b7ded97539041ab06fe5ac06ba00078981e25077f01e20077f41c41de1077b01d3b072f80325ccc106306e841ba52656bc5fb6a50738539c1aa6081aae5aa06b98999bf0bdd6f1da80074e41dfb076d81da406da81c7206dcd7ac1b7606bcae371d68106ea4b001dfc077e01da2078841e22077e41b41de8076f41d37076d01801b7e06e892 (cond (Nat.blt j 14) 0x10a2d000a5e4c86182c10029770a6b400a5d81fad00297507db800a5d0c85502c1002a230a7e01b34002a2267d0029f60609400a7b2e3729e810029eab8dc97a0400a7c4182e01c9373f996810029e5b8dca5a0400a796df7296810029e1b8dc95a0400a786df7256810029bbbad985a0400a6ed09c00a6e8192b0029b76650029bab7dc65a0400a6a1ef400a6e6d77292810029b3b8dc94a0400a6cedf7252810029b3b5dc94a0400a6c50d000a6c18d800a6adbb800a6bad771d2810029a80639400a6ad2ec00a6a2df7192810029a67f60029a3b8d954a0400a68edf6552810029717610029746ad00296f7b900296e6be00296db8c654a0400a5b6df19528100296585a974a0400a7881cf700297ab4dca3a0400a5cae3724e81002976b4dc93a0400a5cad771ce8100296cb8d973a0400a5bad765ce8100296e5a8002969b7dc63a0400a59edf654e81002965b7dc43a0400a4dc1a3700293856d00293562c00293676600292fb8c953a0400a4bedf254e8100292bb8c653a0400a4bed3194e810029276e300292a6ee002925b8c643a0400a49ed7190e8100297796b873a0400a5d65ad50e810028a054a983a0400a3de16a5ce810028f584a973a0400a3cdfe400a5c41fb500297007fe800a5be1e550e81002926b4dc92a0400a48ad76a0a81002922b4da82a0400a482d369ca810028f8063b400a3eed765ca810028fb3700028f6b7dc62a0400a3e2d3694a810028f0b8d952a0400a3c2df654a810028f23290028f16fe0028eeb5da42a0400a3aadf650a810028eab5d942a0400a3a1aa400a395ca000a3a2d368ca810028b2b8c972a0400a2d10e000a2d539400a2bae3250a810028acb8c642a0400a2b96c800a2bdbac00a2bad31cca810028a6b8c632a0400a2a10ac00a2a51d800a1f81d6600287d83a972a0400a3e8197a0028f9879542a0400a3dc1f770028f6879532a0400a3d21e50ca810028f2879631a0400a098ca1d4681002824328651a0400a088ca1d0681002820328541a04007ff41d37001ffd07ff02832001ffc0a0c0007fed5b0007fe8c9d8c681001ff84b20028e1879610a04007fd0c9d94281001ff2417650a04007fc01d270028b207fd800a1fc187900287f00fba950400a1c81dba00c841cbe00287007fac007eec032a600100bf41e3a00bf002ea1d8100be802ea1c810028ac07d9400a2ac1e3b0028a20799c00a284183e00286800dca650400a1bc1f3900287700ec9650400a1d41ee00028680a1e8193500287e0a1e7b7261a4100286f00dc7650400a1f15b7f725da4100287a0a1cc1eb200287b0a1c81f7000287a0a1e41f290028790a1e12e400a0cc1fb500b881d7900b8402ea158100afd6f4007de8994007fc802a5d48100aec1a6900286e57e00286d06cbc00a1b00261d4c100283c00c96530400a0bc1feb7aa00286400986530400a084bcc007fcc3fae120100ab81d24001f690749002ac068b400a0fc1aad00283e56600283800b96450400a0881fbe775002837068fc00a0e01b6f00283907ef72e1d9241002837ca876490400a0d4283407bf800a0ac1ba7001ff907ed72ea55241009f019b2001f37077dc007ebc1db50028250719400a09c28237b9001f600076544040275071fc007cc01ca0001fa800a9732040271067f800a090ce8007f8c03298cc1001ff300c963304007fe802e58d41001fe407e801d76001ff9077c80264fca763904007fe1b9c007fe41f7dcb8763904007fdf2a1d8e41001ff507fd01ebf001ff4008763504023d573001ef8475001f70072a8007f981e33001fe807f901d6a001f21007653204007f8819b1001fb007db32ea50e41008cc1937001eee2eb001f66071cc007ef01ee8001fbe07ee81d3f001fba06790007f8661d50e41001ef406fd4007db43fae0a01001ee4072f80227066cc007ee80261c941001fb8075b4007df81f3a 0x418790db2b4072a8193d4345bb985c74b04282f0a4a0036e1a90acf8dbc29270a48c046b338069f82aed07ff118128978003370a1cc19b21ee3af0ab90ffc2d0292300984300428a03ee0ab9928c3bd4ed1a4cbc283574c632a05d318c2815620a1ac2ae907fe028a743c0a1f41a7b36a1a40070683f108fe41ab33eb0ab8d2801fd198ccc2b350a0bcec428300750a2b4d0a4b801819cfa82ae247f0eb3f007e07a46533232ba84c63b04297537b42f1a1066b4e3641e40698830acccebc90a2afb65d464125198292b53e2c2ae54b6061fc89c01e246232f0accc186c009854705ec06c14f01dac289a003a50aae8fd97dcfb0f95180293906da17a95ec20630641b35ec06ccd7bc2b2f0aaf419a8076ad1f41b6106ef06fc1a3e017d8e902ab93f50a96418055e4019084414a706df0293306d94287f48287b06ca0fa4293606c9c1bf343d32a3f24a43ced438c28e242a242b2c0a098ea00325d4c10a28c1ac2924112bc306cf4dcd09c5e419a55a2975c61b047fd4d818770aaf400668828711bb0a288282653500c990b828670a2854d25cf186c10a0904ad0a1cc6811b8423065fe61314ec101088eb41c6532537a0aabcfac1b200a3b8c8ccd0cd99d82b260cce0df85c85cdf8018a0068cd2bb65398ec10c6e41b6442900de02aad3e933a0a4a968028ee07fd403aa3770aab0fa01afd0a3acc80cc50c8fdcdedef1ef4ff829bb00c98450429620aacd4b250f186c17a5063fc9d81c6c00dd0ed0bf02a2c526469068f029330aab15098c6c15323fb0a188293407f9dcdcfd41fa407edc1c6a85a942a04988cc01b3316a013d0be428ae0a498fe41aff0a2c4f523017bc1877017b818a8017b419af017b01d20002b71061bc19bc002b65074e400adb4186ddc7fe6b0400adf2a1ff9ac1002b605e4ba9ed6b0400acf82b2806ae000addc2b290a5b800add8287a002b750add02aac001863dc6fe5b0400618771bf16c100183fdc9f65b0400ada02aecb96ec5b0400ad8c1f64002b6207ef400ad902b340668800abeee1f656c1002b2d0abdeea7596c1002b2b0ab9c2ab6002ae60a6ac00ab9ee1f196c1002b600aacc0060bf71bf92c1002b38b96fe4b0400accc1f30002b215a5ba9e64b0400acc01f77002b2fdc9e54b0400acb41f67002b2f0abfc29ba002ae8b75d94b0400ab92e17592c1002af60aac8286d002ab10a5d000aac81a39002b2c0a9f000aac2e17192c1002af00aab2ea7152c1002aacb87c54b0400ac956f000abfc2afb06ab800ac8c297c01fc93a400abe42972002af80a1a800abdc1cbe002af90aba428a9002ab4b54dc3b0400ab882aacba9d63b0400aab2e1f58ec1002aaa064b400aaf42a796ad002a780a58400a9e41a68002af30a7c400a9d4293d002a76673002a75b84c63b0400a9ddb9800aad02a70ba9c53b0400abac28b6002ae50ab842865002ab00a9b2ea710ec1002ae70a79000ab842abd0a18000ab9a1daa4ec1002ae3079ac00ab88293a002ae20ab861da50ec1002ab7dc6e32b0400aa902a605fd002a61b87c62b0400aaea61f18ac1002a3db85c62b0400a8eee1318ac1002aaf0aaad2b800aacc1bb9002ab2070b400aac61d64cac1002aa6b93c61b0400a8dad4b186c10029e10a8e1fd000a7801e2b0029bf6a50029be732c61b0400a6f14cb186c10029ba432c61b0400a9f42a79b96c51b0400a6d98cb146c1002a790a9d6e5b106c10029b2632c41b0400a9d42a710649000a6be0ca986c10029ad732a61b0400a9d41c7b002a740a2dc00a9cc1e310029a8078d800a69c28b30029a6077e400a6941e62002a6e872931b0400a689edc00a685e8c00a680282f00297f0a6fc00a5f81efd00297d0659c00a99a1d6582c100297a)) (cond (Nat.blt j 16) 0x4bd858c29390a0dc04fb1310a4ed7bc018f84372616010ec5e8075a92bc36a9073ed6fc4bc019040015ec0029290a68d1f829bf003a43a94981cb55b34ed0f75e83795255e6077ec5d86f81af9073dd2948807807b4ab01e607a500c525083a43a01cb44ec0f6378524077e85d002d1c91bd0a9394ec8f98eaced444ba3773784ea4f30fe0a3f4ae81dbb0a1f81b364b8435006543504db488828f40aafec6109051dc2b651f3063fc0192981afc5291a10a48084b95213af3a81d39d0b8037195410e75e247b4784ff5e056400e5435044d25cb146c11230a5a47c029210a0dd2b0dc028e1073e81ba42f63f6d97e53b047ec00d694ea87d52ca5f194e815a70a5b0de948804205a33a8515e020c7cd7c4287706c4b05210a594296c5af1f500e9d35774ba1ea46e0a38d5d99c4ffc2f42f01bad06f893a43fcdb53e81dee16c011f41af3495d52e47a51b4fcdba55d82a323fe3a64645201c3b83c828e942300854260402150d815726240a1801b2a06ca024e50a8807a428624f70a5fd1f8283600e8d2d87991a80325d0c10a1b91f10fc7901f370a39257190e810a4815a56bc3d4286f22500c56f3a043e0ec067e020a1b138429fc1e54f30a5ec2832005c428f02cfdd2c8dfd1e50f078484a718ed51dc7bc24e00a7ec3b028b90a0f56d55881cee0a3c41b2f2e701298a37e4b11e146500c97450558d99c3e83f4293a87a943a0559028bd06c8c28fb5aa1c2a35065e8b901ceb00283907cac1cea2e300fc8dcc2964752ec28360a0e001e90a706ca41b2053c07a9404ab1bb43f3f03783714fe33e4b90a588eb91c07a022a626d56006bfc03ef33d4b80f74aa377062901c230acb01ce65a5065d65d3186c100fb52a0dd4db82b220690aa43343d0bd0f50a3a962d4a93893bc292d1671828aa0738c29ee0a3981ae106db4c8def55e0efc79428d4841c720d3ed8c0abc1af25ee4323f31b707ca97bcba0223d7f43ae5f10749004a73f1075c97d047f40a0c16897d400670a850406afcdb095284ed0a2a01b6b3bd1e33a66aa3ba4e007384c842853fce9c79029ec16512c4310bf37347b0a2d01d7f06ed8018c81413ef7ee985c62b0588003703e80abf41902950e03c028e5192f429280ed44293d42e0bc0a356b3695bd1bb5b56764780a5ac28ea3ee156c43066e0255086012275c1bb200f3e60abec18828d0d83ac293b112ecdb90b02e96cc29690a3a0fb035691b94765f61275234e8367075e97dcfaaa1718ec101090ddc296c0a7987f019b400f8c2af87c2810cc3acc0a4d83a029384290b73fa3fb42336b3764fd0065313041ee30a0c0a08296a0a3907e8fa019b20a79004a90b54213695730f3417630a048618c2815a74be13498c652a0429740a5da5d718ac13e3547631a04215042010b54108048a96ccde06c804f32f63f943833a06ab82876072bc29ba0a2c92ec1b390a6ec1ef03ab3bf2ab1b15e700ee02aed501d50a038028b53fe0ac3ef3f843736033919180021d09010a1f428f70a2895a52b01feb0a298282b43907fa0306ab01ffb112e6a1718ac106de0dd06b805673b53f533d0a3f02aeb4b60028ad072ac1eeb2a400ecc2ae83c1c108c2e029273f90a306e3f35363340abac28f04a80f42908419b60a295e242b3f147bc1a845697df8c28ae661 (cond (Nat.blt j 17) 0x1071c029bf26e075955f469d9e19d80499d19c49f018eb07bbcee800b04418d6bc1da516b0b0a90e8ab9a8daad9842b81ae90758c1c3f00b754405a98b841ff60a4d9aecbfc00ae0615f55bd0768c5a42a93ed4e0a2c1df3091f48e41df22ad668307a45ac0382b41da21680a94fa5f70605f45bc4bb062a09295b54dc1df2071ad9b437260e012785631959828ba4744320b0990d81ba3072c18dc1ea52b30d9994fc6b4aac0190c801620076b029ae06fb42af63a5002a8b757c56e41cae5a9075fc5942c244340a6201c77081b6d0a6c429f453c2f4071fd7a19f45ac2ab52f10a4ec0432760b05a8d8894841da90a6ac1be10abcce8800a7205882c214315e023d4e06324af2a43ff0aac81da857b57a07394f81fd01c3732a2e91680638579419653b21ad139a8c743a042a2427b002945802852cc28b34f25ef0affd0bc2af3727065908811d01b7c5684ad0a5e09e8ff53f95e43071c97fc706ef8ab0cb16f4014291766706df09904fc2812c828b24f15a3075e42bfe42e07e859643a0429b40a2c81b661be47206de95981c700a3e42bea0a6a94f41e7c06df0aa8bb429ed003436002436002810ec5a059c1f01fd3c4a5b94b93621690a8f81d9b0d58d2a09d0fe01ca5574072d01c6d4ae6f40b874380428ad27406d881aac2e3071940166165216dd2dd6e13a401d8c4815e45ac07285e181ca607c4ee0a8ed800b873404cf90c8372a0e01069a819ff83a962a041cae071f42e0c8201071f98f029a6005804fc1dd3a425b14b10a8d9333a42e27566f623071f41a67072b0013e0764e80a8d04fd0b49218d06dc2a375aa2210c2a35071ed20b87218041a660aed81c3a4be06994013c186d56a07fc2a588601187b19b52cd6a81cd3942a316310a8d01cef4f74633be2210b7521804ab1c9820a8b86b82a320618004ed473216430a058bc006f0999c4e01e6913706d9c1d6543f6641eb06af41ced2a9004dc1e6806e1393f94271365c706d982a58c6010758d1b13c50f56b47a88e47a42b7263122e06d9819371025620682656f0004d01b12f81ce833b1a80a1f02dd50e015e72a50639c013206a4bc073986b17ac1901aa42a400b75460401300684ba073915ad2a06a55f07cc85939034674ec4381f52390074212058c84814015e87c44b81992e01ce212f3fd1300a8941c6b070d002e1d5011c1bfe071bc4071a48a98bc2a2f546310a052b42e150201068cc2a2000ce019e70758d2ac2ba5006e86895d42b7e1ec5640614b312912a3f8421060f0c982a6d2a9244ac2a20071982e1d4a0100b8724041c69158a48900310c4c1742c31b041c6106fd8cc419e2ca87439041d3e07ad000a89461b91b50094313054d401b217a56d0add828694794bd42922a3a417562443b115800121078c848184aa072d029f61233e35760a4f01e777bc2e3349074b94ed1e06c45e55bd5b078c2b75070f4e8d0dd0a07947982a76075f4c0f1272652c31b0588440543108042866ed94319045840503f001950c414b14af07542080429ee426310a04045684cb83e104a2072b15d15dc0318c8411f257006c9c1b2253f3e93bd42e3ff1bb0fec988046ec6a81d7300b7524055802a6b7b26e46b02677332790a3dccf096b3071bc8dc1e3e00adc3d0c47e072a03d56801d801d4c4c152e0b875380402dd4d0106c841cff2634281ec579c6531090418a41a56ab063cb1950c6410c2 0x402e50c41073a01a06fc2c7e4ae6ee6ed6f22f42e8526431a041f61073855f80190c0c10f56e20aaf82150c201333734ed954390508c018723f6322a90738c9cc2b285bb5700aaf1885af06e92901d230aaf43802fc2e9d6a58a8106bb82e148201063b02abd0a4e1498c4281074954fd591b943f2a0a012bf073f800fa07b088e98b4a901cbe26e0ac8d6d95ac1d7556a0a76262720b0d97f06d42c744a43d2a9581480c847d89f02ae30b0e42aad0aa9db8d5d029fd0a5a0af82935072e1699cc829784029f30a7846c8007a1b447e0ac077b99817e18a0606ba01b61074b41cbd06fc01cfd1429fc0a59c26aa5e452b1ee6ab5e547057852c5751c1ef22304500a88001b347d141a60072f81b6006b9c1dab0aad832ef5ec0aad01ce509db1da42cc1b25676070c000f70781b247c101b3f076a822ee5eb073917b59942a98f98981ae6072ec30a5941bee074ac1a3f072f57d82c714a16a05b82fe2eb15598f7220a7f81b243600a98400771b147b0c1b3e0aad01ca50a963d62506b941cba08296406fb41d2a5f5077ac1cfb0a7a82c59fd6dd3f0bf48383d000f50761b047a081ae4074a41a3d072ec2a17d01dea0b1bd1fcbcdba0bd1a99abc1da8072901deb6ec6f00a0f01cfa0f306c89c84c94d8c297c003d01d429d7cc1de91af0b1b91f819c1d28501beb67f5b74fc0832f12f26e75ae07bb5a95a901ce92fb1f00769dbac1cf90aa84cac2a20003cc1d06b82c6d47d0a79c29e62e746a46b5625be5e6076981d6e0aac59843a5bf8be98ac297137c070a419f4673001cc2958e58841941cb60a5812073d829f54fa67d06fa57c41de71ad2829f80f056d072fc29f9242ab00c3725d6012f807ff5d8800f0071063406ac1de50a35ef06f9d8dd7fc1cf40a7cd9ed3e01cb40a4f880a7d95ac1cbd0a7dc70aab81c7f0768c3b96cc1d240b1a91e8408b918f94fdbec00ef0700b1a51e42836073d02a7c2ff0a7ec29764ff0b2942a5502010acf42ca206480c901dee6ae1af72162c3f36fa003b41b82817b0180d06f919e13d58d17f01cb10a4ec50778829f3568072e829f40a8dc6a01cf10a7c040aaac1da00e90eb0a3ed6c01d210dc984804cd41af9072c9a815f01e7c081be40a7e418fe7330a9e53f1cd0006c6ae6ab0a3d42b36077acf9c00ea06b0b1911d19ed6d55e12f86fd1a5ac181b55a407b8dab98c8bc43c83c42a343e657c077a9180006200432050446794fa1b9432650b0559bb150c241076f088000e506653e1a00b0fd1bc1d78075802aa366506fec2076ec2aa1072c94fd8fc1bfd06706ff8bf0bb02963019f96e0c9d90281532640b04293207aec2a6f56e2e90a7b800e10746285f0072941cf5076d85f02c3b46b46e5644fa46714467b5b55741fb1e22e05d8f58d81e255603b04f34ed075d0ae028280739829b5d95e43b04bc02e8a8254b106c12aa3e207bf400be7c1c58957b41ca25610087521052ec8e52b01cf15e91780b0dd19c1db30a9e47e0e0788462b36375a8074e01c6c63d068f01bf5d95e64b04bb03368953c62b0429af0a7b19f99eca99bb81ef93be013cd7cd4f42dcc8201060f029ea07bdd9f0a90061906b5ff5e74b6264234076b929c7cc90abd41c6853b4655b7076b45cc1d0c82010b50a8d41af02f724ba4293e3fc327197d419e72ba00ec9550725394ec1ec5421904c84af8296232c56117f0065320057ec00b216d0b0b10f0591af8fe82))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x106e941f6a183b81b212f66428ff7696e158007d1390a407e065e4ed59d18a0ac920a3fdf91098307ec4ad02b650ab901b223bf69806e901b2084a952a0400a207c07b2fe3b02fba87c63b041d6d06bf42afc84a932a041ba0002801f01e95816c58d97b09cccbd3e9281bc41bec7aa4234fb7bf001ec1dc1f81d84cc1e08065f98f1e8828fd06dfc1b18b199c18178d990ab02d6806b6320c2150c6010630acb5806fe4007907b13107c0766655e12aa0b59828fb009542004df80150c8016f56ba32f00a95200419256ac06707ee02a3407ef418cbe41abc621698c61e94ca81076981bf46b407ed0007612a37a6ef542550ca010d8fc2d60ed6543904a84007306c06d06e0714f46656ec06dd58d019746323775fd2d5ac406bc169428ac0ca8a1ea552810aab880ac901b730a2c8fe4012706d5f65b707cdd0881bb30aab4fe028f5001b81844993c5989ba5e9057355f5270218650a05aa1ab3f94c4241a8c632a04b80006506d06012237c63827b07cf028e17780a3982b2e6a906bac7b41aec73d1e7001801b019c4842ce2421530b058c41d3706ba428ee5ef77627b0acb00065783fdb8833fa082ce0598c01d365213a572e0a9cc017d0660fe0b20a2842afc06da4eecfcc2b2f5ed2682bb6396e5005f01943f5b802c428a02340065425042afa06d9c2b3b3b97370acb4006717a06623923d23a0dc98280403eea181075c81f790018dc0604be06d9188dd9c28e2455258ca813c015084815f528223401c64181d06d8401d508015ff009754704025950010c287d06cdc18ad0a9aae1f996c1074a03ecbb01fe30145db06cf01b30215430a04aa41b30068d44b81cf2b87e64b0405d560c0ed19798cec37254a010c193b0b2ac3725ca017260a7a029f10a5e404870ea4b06740f43700aae82abf013443a402590c015e133600b85260519c9e419c2ae600c53c00c56800b56800b5a400a5a600a5e800a5fe0095fe0096e40086e40084f700753000653c0055790045be0035f40026bb004d07bd2e44c1c6365732746672be256f95881b23064bc4852931b05bf42afc57b522082aee26e122121004c821ed12e68aa89c99942c6e1d6f032a60aced7b968c2aef5ad533418e001311ec12d64aa49c59902c6d196ee1650ca814b506bfcae82f55bd99825ab0bf0b1bc1e745382bd4ff002c04bc7a84ad726f6622b9114f4192a4b406bf82f18ed5b99958c42ca94b9534081e730ace81e302bc4fe074cd5dc1cfc073e82a320abe02c714296f80739c2afa336002bc4b82ae91e912a589b9984ae0353c064a52cc1afd0bb63a56b26a6eb0b2a12e1c802aed063ec1b282694fd074c95d81cfb0b1b82aab6390b9734335378974c62b04012c0ad50a809b18fc2b355e857d072ecad82e58e0a902c685692686e91e70b2992d81cf0394a96bcae11d84063c0297a06bf1bf82eccf36578cac10ab982ae70aba82aec06bfe55318ac137a0112a126963c0b194b5ac4731435a452a0643108058b800cf62927b26763a0acc178d5e01da22b125494acdb902ae40ab9c2b641bf0ab882ae30f608542080401250a6349e49958e02b2e5e1576072d189c1da02af1d48cac5b882ae20ab942b621bd0b2ed5909f42c615a846f (cond (Nat.blt j 20) 0x4517e2654ea849652a061258428107eb1bd01b3f0609dbc4d8429a70713f63fc2ad46e0b93208045e05f01a818716b5004ac4944c84b04bc7984c1984c942c2e7645a57a306eb42c42abb00ca873058a0eb02a4c420162673b0a7b55f50c1ce5946810a0802b3557d32072c670067c429f073e07ff429a22a806088371d520107bc018a8753c61b04ccc1b7e003fc4843ec4888fc7804a84ac2c2873e0ab06d902a690610b7cd9b45d1ca59bca958881ffa0a5fc18a60a7a41978753961b050accc42beb0acc41b7e06e0049c6f84984a18edb818f4fa5b8c2c7a0b3dc2a672bf6ed003e86f42843f04948f1ef476b636b0aee8289cb1bb00215080100874220430b5f0297b849631a041f3916e56d5fa003d81f44946e58d0be1ee436b23670aed81f9cdc1d3006ca18003d43e04886e1ee02bb7074d9d8c1d90c6016b03650aed18cc1de02b80abf41c630acec50a4dc29eb1029bf0dfd80318c501074b40076071004803e83f83f01e17818c5ad9eddbc0bcd2bd6c15fc196f06c8cc98b951c468c01b30ff0fd0fb0aec9b9c70a18998c293e0acac29725bf6b56ef2f243b3fd57e06c881c690a1c158000f76bb070801be52b3003c46bc3d88c03cc3f03ec6c42f01db10be0b3882b210b38c533d4aa5f96ba06ffc286007dd41be4528731a048acac57c9afd2881cf206bf93ed3d41a6374fedfbd0a0c42816e5a83c61b0401ad6e163d3260b7882bac0c2ab346743c5ed003d83c41de3061fc7982cbd070e02e150a012ac4a406fe400f23a42ff07dd01de1003c06a43c43b82590ca016a133607a3a33380a6c0287e06eac79ce8a1d6a52c107a8c2a354340a0c4283687a542a04dc479a0a94c681078b400e40ea1a40ee7e306507489cbce90fc833e1d2a4ac147e0b0fd8cc29232fc07c006883a02f4885ff9ed5ac447b16eb07ec0ca594281428651a044d01eff33c539002fc3905fc38c3a818c7f9ef819f806d988073f5ca829fa0ac841a9ab97e9fec293e11db8e532760b04014c40c166b070b15a9acc1fb706cf01eab2ef0609c4c508c4c800e70600e50e62f55c2ba80cfa09077c01fb92aa62907bec9853dc1e200b1990c8ae42cae07fb9484fff5d798ec1002e42f07e42960067cdacc193806bb18a42dad07be41bfb4ac5bc0b1904ac7d61525cac123e626003885e02f42e838c7dc18d6941ff056e3e46e14e30a4dc1b2d1ed061a46c8c3eb061b01dfc07994287e23d064dda856ea14a582c11f2002f03805d83842f82ece99fc8f917c92070892fc1fa6277a84d63b04f85cc6582c166306ddd5ecbb612a54e81532960b054c6582c1242ab707bc2129cca8184a532a041bf0da7e63b041f2046a4e44ec3a1a52c61b053ecfebb68c4241079a002dd49813650a0a029793ef066e46a9d4a8c6c1002ac2cc2c429f20b5f002e109015f7077c02c7a82a731a04cbc283e086981d7e36107cc400ab3ea2e10acc02b72002945942bc29cecc2aeb0738dbc18e4183836c0aaac28e50b5e10e17d025a72b77c2a7243a0084213ea067f49b82b2d0a94208059d10ad09d442815377ecfe651090400a81600ac1bf0aa3270796393ae27e2a02a227f1340685bb3ab0fb8328050f4dce1ea4ca81282bf50aff42aa42ee3e44230ab902b270a9b99bc01bc5665600b4d800a60a707f0a013c13a06ea199c19a76650a499ee8ea916ba061cca065f0909eb81aab4f80620028c2982941fc2846e82804ec1d8ea4197b20c88edd9d0ed01d01daf0dec401950dc14350ab80292866b4220ac801be6 0x498c1c700669d48c8da54f186c157c006c86dc9c06d46ec6e9ea5ca52ede98b062bd391da12f82b650a3a01b0df429ba4f47b94f67e2a73c61b04fa8ff4296f3fe3e91c406483a941a043860e9d06817ba072ec1c7b5a92cd071e02bfa07bc42bd49c01b64ba5a95a706194fb801b61b50053100041cf9070cc40b1d9f4b757d006d0183e6f8077f81868354f81cf800b8436060e9d46817001b0266662061a4c082b3b0a2f82bb80620debc93e1006bc6b12cd6c8bec183e3e8006b89906a46aca77d6fd4af77a4b20afd16c42b390a2f029ae4e87b62c2aea3f20b0c82a6e072ca16a50e810c2bf007b9dd6590e814fc006ad2b8c9504281009753604c005f48f840b299ef0192e077cd09c2b330aec1a432510b04019440c1005f05e08ec3fc5f4680694183c4af7330b5b12b5cc58c58c929c2e217a47ad00641030513e838fa82ba90874108050a584281ed97419054f54ec1b7523e538742a052a60ea50a8172172323a0b0c02b61628060d1d52586c1077a402332b217517d47f00743220419e80729c29e84a50c2a3b119d018712ad0b7e2165842810ae90183e578005d45c81bf7071f95e54a42bb40b0bc2bb9005cc5e45b85bc5b08bcab85dd899e84ef42c2c62a7ba6287ad47b4ab7ea0a8e19c4aa820aaf1af028cc8c2d82afc009dc1d703634ef005a85c85dc5bc8b5891dfdf95b951e4a8899c18fd2314a00b83108041eb0573071e82a3422d4a0091ddd888cc1fc2df2061ac017516822b2aa16d62277d3b94771ff53b66d062067b82bb4005a48a05c85c45bc5b85d05d41b7c7e87e54747e26e24763a367b4243e43a50a7a54067a001d4c88162122d188b81bf00818695721d1b41cb523022122a4711220a3cc1c66005bc5b88a05b45b05c85ccf895d1b802afd7e447211dc4e84e8d4fc29e70a280522d06fbd1d1880186857146c22f081cb42202294701210a3c81c65005b85905b05b489c5c55cc2afc0ddc14f9afc29e622c7e34713a210186746b22e0a1fd7f9de4ed418663e15ff5607818fa4fc1d1bfd95042410a3c0016b5fb06373e005985b88905a5af0287c228617e82dea22b0a8fddb579429e32290088c5a05b51c1bc91e5fb8df0df9dd4ec43061897fc2baf0609829e287a953a0489c899adc8a51b4016b1680e537c063d11a402e1d1814f537906088ee890aff5ffc1bfe0a6803954c61b057dc287746856c15fe14a878c016513d1fe1681631693790b199df0f9402a54c010dca53804ed94c54bc2dcc42014646b30a1cc29ba5f3220a54c61b041c3783a542a0428e3220001cb332d4eb4b7366004d85804fc4f47dc58599c187542107ee81fbb0b0fddd4e06cfc2b7b34fc8f919cd58028d9c028274635fe6e63703720a5078b8286f4644600c1fe20aa802e108201004d04f44e84fc7d42c3d7733bc7740acec1f740e10a65b50a784a632a0433ee064a41ef0063d7b694c6414a00a8815c429c1832007c04f04dc7c9ec0021d49810adcc306dfdeb829159c20ad8c28690a7f91d418300a7fc013a3b443922a22f07b885cc01ef26e13953f4ef00c932105089e84182d23f0a7ec2a2977f0ad802e1c8201b87ec3b04012812b13312a13013726a1311351eb12d12f0af0b43108053e90d5c802c327683b11c1b323e56672337ea51b8cde02be70af075a1dd5995ff5be41bb1329402a650b5682b6c2c1f695a9)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x10b1d81da876e1e95bf0a6f1fcbb654c641075edad83b4022d2ee2372382ec2362020e54690a5994dc196c4f80a2c42d36061b01c360b1c83e04913a52ec18ac76a07c942a710a2e43e4022c2ed2352371c1982d35061ac5738202dba0ade820b0fd2d94d8c9c19bd64ca402ec2361b01844403194501064a82c021d4420179dfd4d452f14630635360b85ee7793ec008a08c0ba48b86b48cc8adcdc346274188589f882d310619ddd81d37075c82af11b40b70b1bc2bbe060882926079842073ec2c725b2078ac02272e80b4c0186606598cc42c6c4b73e906ad03f8286800b9c8b418307b60e36330aef0022522d2e62302287317c4fdefc2d2e061912b419642c19250abcc2da16a4ca810aec8706dd802150001063dc6c02c2a0bbdc37ef138527610a051d499802292e222a22c6c4edeec2a780a9b5d658428132a0b87508041cf24700b198022422b72d4c2c3709ce9fb81ca60f53fe1200638401fd2be2252280759c2c3676d0abad0dd71370b498183c4a51aa084802cea52b0b1a85b06941d6a5b3007f0af42d25060ec19a3112a43a01cb8007ec88caf08848990d5ca951357b546a0b2e42d24060e8193a381ca373811dac19ac0b0d0021d510153f4a41270aec01d6706d62416952752816c0b39c3983f5094c428100880ae48847f888cd484c9ec819370a7082a6f0a990c881dfb073ad5d02c3f211a472f80ae982deb007dc7fcae07f47e8889fc511317b10b4801836064d9f8dc901de506c9884a40d4841a829301694680aff82c3e0bbac4b16c61529cec1073a4c8001f52b61fb3c2cfe060d11f551cc428107e9cbc48e2152a4ec185a432a04bf01df5a43c61b055b400087536041f340ae955a8ef401ef1f62af1ee1f1204a1ea10f42cac6fd064b42cf7060b45c10a03078b4183a0a3a44885e8e8cdd02caa0a40ae902b7c065d42cae2b30699c277d73e1230aad14882d3a6f1260005c87e03c019380b2e96c93ec18793bb5e15343fc007b47c87a07dccb07bcab47e06064ac1e2b060e1f8cac99f13e00210c8810ef0ac9dfd56f0021cc8010a2070ac2859e02e7173a074d018ea074e9ce0ca144281a85c61b0401e91e52a81ed3271f31ea1f2062a53e93f1df9e802db9063063a018e7519f99fd3b9fc5fe8b07f07c43815ef8ab53cd9d59e42bb4a84c61b056da9d7186c1072d018a5328410a041be30b6f01c13e1dc5dcc2ca0072678007b8784a907a5067a7ed07b67b7f64f07c18e3063913a0f073c97ac196a35908aac01e51e01e82a31ed1ee3d9e5fb01e93bce073c57a9e063899e9fd4196931b94a0b2bddc4ff1807815fa018e34e9193dddec40aca41c08259064435432072c42e14420185a741a0401e21e51bd2a01ea6c18bf313b19d9fa59ddfc81dcb073b979c196624fe5507583a951a05f9018bf4e50dca738053c8187f0afd960a7f8fe029fd0ba74380401e61e776a0ac881a42e9d4e0136a42a072a4f006f13b4025d4d4107bf54cc01ba3f14ec7700dc9738042beb061d81e2c0add1d953a82a3d07bec7526006e07806cc9d84e8266d7e84e24418b54ea76e0aa803a4186f06b078b95e801bf7ae72e4e07ab082be71801b51be2741ba1b91bc1bb1383c18b34e6061a52f5785780021d0d813c1e4186c76256e6e1074e802dd0d813eb061c51b10b029a9 0x47ec0214c8010b1a82bf30629c18a35f30a9902aa4122535075c1622707fd402ac2b007b2b7601e8accdb08c0ac41eea063dc193b1ef1f0060e8f841dfb56d7390b3b818a2114813e819670669018be061a81f21519640a04ca42b2c7fb07ecc29a56e34e4075b81ff382a951a0402b30772ad2a92b5548b4ab8da41e0ac41ee7063d07b0ef95a82ceb060dd6d910618402a591c120186607bf5fe0025d504107ebc2075a8407fbdafc3066981ebe0ac9c02b02aa2b1075481d0d9819351ea1e9060d01df5733061f0eed6cc29a007494c91fc0197e5ec0b18c057707591af59e02e2f7ef5eb00abc1cc1c8aa102a93641e73b95e8064cc7a01832077ce0a99068182a751a0418b40afa002a106f2a52ac34894d841c0a9ca9819301e51e4060bc1df072e061dc1ebf063b0ed95882ce35e5241839075b81960e543109053a365f952c1184065b818a807c84199065942810acadbb82b6807f981d6182a941a0402a027f06b2a62a1064f9d060cc2be5060c846310aef82c681f500a7434041d3e07f8c7d4027d06827e181a4a94ce89fc19291be1bd060a01de97273af5be0759d0c5d82c1060c41d6768182f1e613563d0628802e0c9010aee82c6407f801d3b82a741a04009e90027c3350642a05ac4ef2019a01e21317ed061b8187e72d4ae4b0081841d62336075c88b8027d27633227827c2713342a027f2730631c784186d07299fa8197f7ec00a8753044bc187c4ad0fba738051c418ef317640a0419694bf52b1295ad0076310041a67062b94e818ec07294c5d84281064bc1f312211ac009accb9c2741f275df818ab30192e1780609d2f02d2b15cf52a52f8193d060e9ff51e91e02cb45018bd859652a05bc018683c18f40abec7c82caf4fd3b4061f97d45c5cb42e10420184a931a04026727427327127032a26f27627277a4e4201d6a0aedd4d05d1198192a0638c29a267618186411cd9e9c1df146952500ca8550418e606b8c29b32fa085b05c9ffc026d2731ec060a8182b077bd6841fa11f5062bc2c2e0abb56e5390027026432726d3252721eb6730c18e54e97f64a00649c5c418204b50b4914c449825a01ec1ea071f0cc4026f26d26e263324326271547a86d818e9079f419650618018e4064985c1ffd2d02d237764e0075982bb35300a3a479c18e31a3066c42d6617e17d009b89b09889c09a87a49c49b4c94c8d47f447e064945bdff92cc2d224bf075954bd3fdbac28f30609ccbcd942dbc0abac28210ab901c7a72d1b55b2074a07a9190182607eb60a58c6811a0062881e7b068ec1c734ef0a6b868429b3009b89b49a8c8d206281ef15b81839062f15e8f7fb1c347e0a5ece670065890c5842c10099099d03cc849990c6182c17f7064bdfbdec11b11a81ee2187060edffbf14c8241207e40190c9814ee4a6065e5ad02b2807e981d212002672682fb3098cbf498818ff074a8010841c157321fd018797b5567060c818bf062e81e734be064ec7477064adeb11981ebe319650a055e10c5942c1429650a05fdff950c64157e4a047e0ac89ab01cfb07e820aa4c681008fc9848f48f08f8bd851ba23b26007fa81d2356d431750b0418727ae560060ac18ae4af4ff7650a5b4bd99899857c1fbb990c42414307e30b8b12882c91b42ba2073c8ea819b3065b94b4ae1fd81dbb2ba0af858854f82cef0a8ac193b0a6c41eab5a32b5676002065bc023a23923823c1b606b311ac64ec4ac46d0e90689c2ba00a5a94ed8f85543961b0401d0c4c17e8) (cond (Nat.blt j 24) 0x10040f107ce4014f8418fb0043be065f800c19a2002065f802fd3283250a90620643260653223bb4c2a0180ca43b1e8c2f3d0b4fc18f626a24182c0ae99c0b7f8ff19855b42d632211418777790b5942865101c3754a632a048941dbf27682a631a0568c1f3206bc82d652384fa074a802fa3250e940298c88185f2ff09dd82862182ba33f956a0b5818f82d62060a590638c2f3a063cc99c2d322e70ad942a6c0b6e56882db5274076f400a40e80612f874bfc9f4ee4f4382fe78180294c8450ae882dfa77f0b4ec182860fe15a47f418350acf02cff0b4fc18e2067d01937759631a042b78429631a042f780ee275063a14658c2810ae90282106295cb94bc283e0b306d2bd076e42ce20b6c42be90b6d42d2e0ad8403b52f42fd2ddec2d370638077f70819330b1bc2b750a4d5d9c02f42ff0e328be41fc2f34063b4985dc829340818bd078888949fc02f32fe6c92f20e23b164be0bec18be7710a4cc2c6d06ba803590d417fe070802aa80b4e84075801d2176e0a0e818610b8f5fd19b08a02f32063ac8fc2bb76aba85d64b041db40acedee09ac369d0a01263010b8bdc52ee5cebd6060f82e3a062e90a8cf8e062e02c7c0b1a42aa5064b488c2d786a80033ae064e400819390022ec07ca803930774122f32ea26f2ef627270065f02dec183f0282f0a88d4f54ec2d31082b74060e99842e3607fd82deb062f02d7100bd4bb8bbd234f44ea89b8bc81d89bc197b14282e53c0b6a58d58983ec2a22064e418b652306fb41877009852704197b0b280192c0b7a818e26220638c19fb26407ff58fc2b340b4d02d210a7ed8bc015084c15705644e323975c932a041df267b009a8e241c8bb8bc4e90e981c49ac19780b1f42de75ff081e220adbc1bf50659018e05680c2d31269198b0ec002693483a32ed28e94b909a818340dfc020658c40b8c01df463f5375717e70b79419e02bc0bd9002ef2683072695fd56656a0e0077cc02e72e806e21088bace8ca2675ff062f018ac060c01df10aeac2d290cff8cca1658ca810b0bc18bc067d01ee40b5ac1ff666b00bb0994910b98e85080b941def060b89997e9f8c1bf30818b26730b59c1dfa00506b0cbacba018730aea17e420649c2b650a89d4f01dba067c82d7c0aca80101a862bd2ea37f0ae9c2d2507781ff51a81ff80779819ba074e928018ae002142d7b00252b00237c061d400cae0794008197a0050802b43782bd3f72bf2bc06423c2bb2e31419f0067bd7c57d17c819f256c062c418ae07ce430b6904dc18a362e077901ffc0779cdd42d0fcc1de65360ae882b3d066c018ff218640a0400622e1083067c41f2b067a97d41864075dc02e02bc0a40a1a47b82d720a24f800afcae028cad1f3f33742b12bb2e007bc818ff70186c0a1a04c09115d450b3d82c610a4dc28f400853240428306af08dc1ac9ef8fb818e57ba7b542a42c6a400284dc88d8280ad81fc1c53d019b15f836901d2ae2bb37170ad829e93ab3727685bd07fd418e36b80ade41dbf00aedc2b407f2ad3702346050b5f001d50d81075f01867075f4286308187a0b0f818e11364fd4ff066b81d7e0b1b8187812d07fcd8958901f274af0a8dc068ad4ae01f4ae4db8acd7c82d7a7bd12d0ba803d829320619c2c2e 0x4008329cf800c186e0033756770034a94a500344b0a998008dc5007288007d14194308dc42eb106fcc1ce00bce1ba1be4186700610f0621c2ab87b26a9078ec00c181ebc008a0a3840081e429a301e0780ed0611310630a5342a81882a44149fc9c49c81931268002141842da90030a70b698019f0ea2ea0050a30e90b0980103a0032a1d4100533c66c00533f079a001018a6003060fc00818e3003080078584915503801ad107a0684e90b7c02ce2249c8006807933c07733e12333f0bf07c483801ecce41a94060fc1dbb077dc6116982ca16ed0b9f80150c48106edc2f242a0089ad88c2d7926832d6770a1ec2d7b2ad0aa956ec033a337066401a01e4e1215298ac10b9ec183c0b1f81f336ac0b0f02db47f80b2f8297113f777da4e63b0402c1942e8e3c3f900720643ef0c9b040065210041937002e4d0743350b7b02d652610ade000b82c3ecd06f0b70737ccd8c20f062331282deb0087546042dae7f2076c81867268237066f02cb80a5ac1e775f000b542105ccd0998da169cca815b127c73f0dd5298ec10a69c1c360afd800b31c1ab70a8e4a88008aa81a53dc00870f4074d000840af6819ca94008f8c1a22)))))

theorem ok : empty (outer blk 25 700 26 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H1]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 25 700 26 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert x3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert x4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748, v3294]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert x5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert x6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564, v2492]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492]
      cases h 9 11 12 <;> decide
    · revert x9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert x10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v3567]
      cases h 1 2 3 <;> cases h 13 14 15 <;> decide
    · revert x11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert x12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert x13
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


-- Machine-checked case refutation. The case split (the parent reduction) is by `fastnormal1`. The checking
-- framework (CC8: premise codes, mask resolution, trie database, token stream) is copied unchanged from
-- the merged sibling proofs by `fastnormal1`; only the pins, the certificate blocks and the final
-- assembly differ. The certificate was found with CaDiCaL (LRAT output) and re-encoded as linear
-- resolution chains.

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,true)],[(291,false),(3567,false)],[(291,false)],[(2475,false)],[(3567,false)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x6e77196810e31af1b00a85438065d508641c954219046b950e58ac10a87548046e61f7256811fd0f5632c10b061d258ec107432080402a72642a82772abcb96319042c81e82cc2d02a59520100c6545042d42d868c02a02ab27e2ac2a92a32262602a42732a7b97dc6b043ee5ce010eda838043fc2d45e44e44a02d85901c46ac595cca586c10710e60ff00a832404026188c1502a0842010862108045ac021c840107300a7324069f718a8187dc61a043b69d2010eda758042fdd2a0ca8175a832a045f04c9e134744d452c1dc1e01d84a83ee50e0106a432961b048805947b41e90a58c68107a009bc8b09c08fc9cc9e07ca0a590681b96c54b045cbfb71524117b07a681ec3b41a54c9906c107d0f9009949cc9a88e89b87b5b12e38031905410096410043ee50601b94d32b046c642109045af2e590241169321640b045c83718ca01007909a8010c84c10a94218043cc02a50d41007e88b48e88e08f49849987802f04845a02f4e3c4d83d83941f018437190e010f91302c5cc018c84c1170321650b05387dc63a0418b2e5942410e70ed8428041982e03ca10a586c14c48c1d508601067854962b043884ba17718e81008bc6d48b47bc8cc8888c88d88ec37190a01541c0cb718681b96d32b043cc4a03a02df2e58c241686a802a58d41421630b0591bb0a96218042a10860162e5b0c2c100c62150613718a815a1f718a810ed84180403194941521630b042ca106582c1504942f41d50420185dc62a06152586c10f9007f86ec7fc7b888889ea3719281b9dc64a0617719281a7b943a050ca582c10ed84dc63a040318c541879631a06e5b14ec1fedc53906e5b716c1879652a041f194b186c1542631b06a37196810ee007ac6886ac7bc79c7a47dc5c47b8372a0e0106c00a9831043ee60a010098721044affb718641fedc6290449448bfb71964100cb61304032588c1a87c62b06e5f18ac106a00c964304032594c1a32b61b043ee5d2010fb9758043d402a4c9810c4858fee4a813d2006d86e07905e06f04f86ec5d5a07f0e66dc0a83208043ea0ca0107e0b40b20ff6dc5c2a1d06010ed8748042a1d0a01741960b0401d0844100da877061f724e8106487dc53a064cb186c10f3532c60b042a48420107e054210805d254ca81b92c61b069fee4a8154a832a05d524cac10700fa754804295042010a4a7dc95a06553186c1005f86806905804f44986b068c3ee60e010660ad0087326061e594e8100f653507b73d96c1879643a0403d90d41edcf64b0438403258cc10734c3ee61201874962b061e595281681cc3ee54e0106e532961b0615258ec10a8532804b0ed8758061f72528187dc43a061f70ca81432c61b042c61e50ca81076b94c63b0650b186c10fb94280401661261720ec0620fb9858061d658ac1875964b041d50ca016432109050cb182c107521080617710e81852961b043b614a01004e44f859c3844b8032584c1872961b06e57712c1b95c61b06e5718ec1879543a061e54ca816543209054cb186c165321090403150d41b9dc53a0429c842016aa3715281a7b932a0610a546c10a84328064cb182c10fe84280613b24e81004904983982b3b7ee62810ed854804032580c1a8fb95a043ee54a010fb9548042a150a01542961b04a064521960b061770ca810a852180401210ed12632e5b712c1879642a0403190941642c31b04d074210804007a0e70f70fb0b40f8832961b060ca582c1b96dc1b06e5b042c1065002bc3cc1d43c83d83effb710641fedc439058cb106c1b96c43b045001c03d82a83b82f43c718c84241621c30b061e58ca81079066002b03c42b82983a85a97c64b07fb719241002ac3b82a42fc1a428c39c2daa5f71ac1fedc63904032d8cc1a8b632a06a5f18ec1fedc60904c85d82c1321c60b07d8c84241a8b732a07b73d8ec1b73c60b06e770ca81219730a043ee4860102a2d90e81a87b64b07190c82416400ab07e06f0b3b63c10b06d8f706c1fedc1090400a7b64c30b0590b0c2c1a8b642a04007007a0ae0670ab076320805d258ca81ba9630906ea58c641b96dc3b0485d8c281427631a052084210806ccb0c2c1a84b32b04006b00000bf041ded9770ec1749653a0421d0ca015432109050c9442c10872108072d944241729651a040061481d81badb715281b64dc3b07fb70c241fedc319055070c2c1b64c31b042590420100a06e4bfb72a64100806c060fedc869040181a8183fb71da41004068062fedc96904000000df0419403fb714100540036a59c10056c032a59c100438036ea44100000033c16c032ea4410077c036618410057c0365d84100564036e59410035c036e58c1004383b6e620100000027c13c03b72dc10074803261841005480325d84100830032e594100628032e58c100438dcb98769040000008f045000005f07b72e5a410000001bc10c02e61841004140261d94100000007c1000000f040261d8c1 (cond (Nat.blt j 2) 0x13ec3f53bb3eb3ef3f4645a4c16a22e16c13a26a2202e40b31c4949c87dcd9c6fc498be87e0deffb70ca41876932b04bb87dee5b0cac1076210804bb458cbacbbc9c08ec8c4e654c32b044ec49803ef3ed3e03e237d3683a23e63b53e93ee2641fa4c59858c60ad16416513448bf06ac72480e837507d00dc8700440a01ac0096430041c81cc5c81d41a21cb106c10e80652f23342e70642e800facfa4f84ef0ef8d90fa8df8f88ec4f94f162389807d84fc032585c10a82f70063215040318c44136e0761a400c62110438048c4f08807fc4f44b0bb0b8880fd0fe8758044c42a1d4e010f9754962b05d6590e8122d07426d0e007613027032b2e60773a1fb6528100874240403b33a23bf3733b73a63ba3392e52bb2bcb64dc2b04bb03f43f878c3faa0e0100feda5044d09b1475200d8735048d88cc1b43fc9989f09801bc3f89a4ac103242bf832dc1b058cb706c10b61f72a000632030480054324049a888a9d6d92c1742961b041a83fa9d60100a7424069fb6528100d948d4399f0fe854804a983f217b58e812a60e7fed620904ab83921d358ac1003e8b0aa308c0037d3ab3a637f33f3a337232523b00a985104ae03a43a86bc032594011af2af2a52a6647fcf4088122aa0a62f2642c10b054739420a042a548201b94dc2b06e5770ac112a279c94321906553042c10a00a8540804894037b3673a02fa3773343781a627c00a8754058a85dc2b061d7712c108521080490a87308042a1cc6010fa87380401cc844126b075cb9521904b81ce548281652c10b0402ee37433b1ef1ec182e089c8d655370ec10b626800d98d90da4bb0db4ce4dc8c98da8a804bc2bc032591c1261221446c87dc7c43808889c489cb26e1ec223642c51b07190c864100c6435042b87e42f88845cee5370ec10bb1f11ee1fb2b60b2942dc1b071950864100954220498003655141a8ed95a04033b33e2fb33f32e3623672e12371f7cb96419043c49883c89b49b05ac032504c116b1bd852941b0594b106c10f01fc16c1281e800cd8bd8d8cca4cd0ce4cf4d88af02a08c87c87845e04f44f83f83a151e00f80ff07f383b61ce011a21e71e11f30612611a610c86410e7432651b042a10c2010613c1806d86fdf4150d842c15459930a513a00cc0cb8cccbc0cd0c8ccdccf06e82aee7718e810fb9328048a87a86e48942a87b44e86f83ec8ac3f03fddb96c51b048f41e4a884fa4cb042c10721b9654c93b054c9842c113f1bb00ca4cd0bf0c9c00000bc12ae32b32f1b20aa16e16d1b31aa783cc1d86ac021cc9013c8d00210c881327651a04fcb96519041941a81f003194d4106600c88cbccb4c80bd4ca4cb8aa0b88c983a859029059c1d07f86f803258dc1644a83b6142011e50ed8538061648428198532190403248441fedc21906e5b70ac10ea171288d06a851ac405981a05aa5d0c8641872dc1b04150c820126c07100c88be4bf46cc6d21d658ec11b71b40753208046e10c9842c1cb961090402f12e42f82b12f52fd1ed1ad17c270009632704a8c0324c4c1842931b0614a4c6c10087426046ba1f719281875932b045f002e92f62f42ec26f2a92ed2f52bc2f00f006b12f6c79500043211042b07d04fc2a10c60108543180401d0c9011402e58d410f30bbcb93219043ce1d24cac113e0f312f68184506200b84bb0a84b94ba099cad0bb418c49c6f45b07edd5258ec16ca2d812d0fe8748049c8b87dc65a061fb656810ee95dc64a0612594e811bc2ca1a800b9cb94af49e8af8b84b98ab49802b5c0ff30019084c1cb962190551f2632c31b058cb146c1269fedc51904398654025950811611b51220a8743806e5770ec123a12ac6532190402b02bd2bb2a32b726d2702b42bc483daa1f71ac11ab 0x439c8f48f8c8d090fea1e5cca81181b0733733637c142b4cfc8cc8988fc021d0d81749320a0401d0c8412684633fe2bc36516413822e2662312321a7013b52b13e52b53c53813d11cc2a109c4f82e03888e08e4bf8ffcfd4dd003fb2941067b97dc3b04cc43faa1e0100a873104e947fe1d370ec12271a600a743404fccdf898c69c4f0984e850f0fdc4ec6a05885829d7712c10a63a517317f00a8534045843b6552010138d1e93953a93852d928d39d2811a53bd3982cc2d01cc02e58cc13fc0dca87804df5094bf1084ff8bf8efcea0cd4c8d53245a1ca582c13a82f20763b3077201ec63771a037a141f0cb0021d058107c32f33833624ce43b44a4d94cf002150481a8dc53a04cf0cf4eb0ef8ea8ea004794e836f1fb3753e8011851ed2fcdc7d90c864136e363012e52dd3952f11e52f4bacf88e80ed4dd4d901c4c98dadb0721f83661f033237b32164fb92a0597ee4a8137b33836033d38df503b7952c61b0404b54724a643b4a84b34e14754b90a53b13713600dc310804030c854196dc31a04fb9dc31a043dcf00321000429cd958fee46810a42372fc3613f33ec2ec82dc31a047b4794bc2a3190e812f0a8c653a043b60820136d32c33333833036f3343310fa8528040214808136fa8ec95a0654b182c13a70129918d2a51992a92892910f51b11bd2c90b03ac1d8afcb80e890e438003b70d413ee932c31b043a80318c4c10a0fed321904ba81dcb9cba00358c8c17cef8af8bdde759210a061e48428100cb64304b85a0a875080550fe8708061d34cac187dca4a04c9c6c61fb296813a5a42c61b04cea94b0c6c100a94260402a54981a94d63b06a56d92c132a33f654321904047146d47e4314754744644783f747d36d00b963704ec581ae3b03aa0ab1ee27f3ef0ad2a04224231b92a100c930304686ccb0c6c12a0872930b061ca4c6c10072100042a1c4201103b61c2012b6879320a0469cbd41ecdd07a09f05e09f4da8cb49c4046b42747243a46e46a33a1b03a71e92ad2ac00da8700480a8740804ac5d24842812b4b92c31b04ae8af42b4b829d6ccac1a7dc65a04c8d94b0c6c10118cffcdfc8f4031884c1164874dc2b045ccd9004693e24384683fc46042f463ba8762906a1ed8ac1181df2d8c8641b62c31b04dc8facedc03bd43318ae850eda878049a87b63b04700cb6350404333f043542643f43643a3f34374313b9065ba8321904ad4cb89aea3724e81a8dcb3a04acb3210906a1eccac11ceb4da00258c9813651ee3741f7a8dc63a047b07e0dc099cca8dca086582c1a8dc32a04afc3ea086012762aa010a0eb84850ad098fa10b0fed0bd0d324c842412602613232e3061edcf43b07b73d4ec136e061b97c32b07d0c84241f53210904da499c9a0ae41d94ca0133b00c9431072e594e411f52a933323133f3272203281f710af47b8d2fc08c26c5902ac33617f22323432501095085088ef90a8cf9a1fc16133571d25886812aa26901080ef0cf02a1d46012ad759621a047e0cc403b83f93f737f3b93fd3ec3fc42042500fb9820403fa61812f32b327900fed950403fb254106622d17922b385278343b61c6012612a6148d879c6f0ac8ad0acc31ea13127e2233731ec1322243878c8950854932b04894a80a2f01f417332a2281f72f900ec8fc8fd4fe4ff8de09d260c842412742ed2ad32b2a13291bb2ee1bd1e22752e10ef2a222600f8cdd8fccfdcff000c8414108db8ca4c9c6c02b86bc9d803ae3f23ab3f13f53fa3a03a12003724d0100dc634064cb0c2c11c4aa1e5886812f100dbcfd4ef0ea4fb4fb0fc079c6d0c80c84c8cda078031e21403e83f33e636e3a8)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x57dd8a8bd97e58818916f58857b168c031d8dc137e46237f0aa5a81eb06f79d36e0b90ba0bb063008764705b281a15d8bddccb086c11e22f73202cc739652a04210c8201085320806d9770ac12b49753219042d82c03b5d4e011a30ba08754380405f55fd5ff5e55f95ee5783640b13740e20a30a446a16d92c10af0ae395c02f061b9a84b63b06a16d8ec10084326040214c98156f27e0c05f35bf56b43136f52e56853e0b81c05f65ab5ef5be5f25ba57136d4310bb0793363653375603fc4fb579752961b06d97706c10b00aa0a40c2b4ca82bc2150ca012a6016e93a8aa53a0ce805ed5b9565432630b042c95b91fc2bca9405ef5b75e25a45e82bd5e75eb5e006f2e43660700714290b40725765771e00775672f61621a20795681e45661e6742931b055c41f01e405b15be5a25e6573577575016fd7b959d6f57916d17a168579402a1cd0158021d8d412bf0af36252e08643180572f71842b1242a41d8c42014f353c431c30b055b805615ae5e25aa57b5bf113b938c506d2092b0530016e97956e179d6d95816b57856a55e96f902ba33c0aa33d5664b60b60b72f052a4e6cb6421905e53856a0a44842ac932c41b053ad381ce590a810691052ac52c016e54f15d96e96a56f5694bd0025cc84108732080434f64e932e4e75294bcb64dc1b0419405a15ae5725b65a5526b63c41b054993910cb042c1b9dc43a0405ae56e5b55b15b95a156b5b05bb53457d33007e07f1eb2f753a4aa0aa07c009632004a8170aa2e346087dcb4a047e12e11181feea1d9241a87b43b053eb2d0c864153a07643280405b357a5ae5675ab5aa52607200742020454602661d0b52bbfb7102414b8631c40b06e4f106c107a0158969898e50b042c14f6015816915cdca50c681729430a041f190f042c10744f2073015f14e55fd4f16815bd68d5e11e01e10bd4b94bc3ea50b0c6c10664354b1b94c31b052b9288c641c30b054b9ca5042814e806b015dd6895a94dd5ed3f49c15e95f95cd690032d8dc15222f80fb971804025c84413ba3b9064edfb97a041906c0af11bc1bc021d91416c01d90c81cb9643905ca5906815d4854885ac0318c0c1121b96c31b043ac4ad4894fee4a8116c16e4fab65c31b044749652a047893b0f853b86d082bc2e2008752504ab10ac4a805753b652ea1d8e412b9a87b65b043b6a02010eda828043b6a12010eda85806a2d902814b7a8b654a06a16ccac1542630b047bc21d50a01527631a05d77192810ed752804056052c2bc008743404025d0c4137c1d2d87dd2cdca58c6813f03a40874208044850a58c2814a6014cd5814d94f94bd2e54fd3cd4dd4e949a61cc86412b43783770fb972804021d894116d27942c30eec3e09e89ed1943f138c9f118c3ea1ca010a872080402a1c90133e4356801cc80812b43b03b32a64a143cb93dc1b05ca4c428114de002a1d10170684c8ce805fc5cca849b09b7194c82411e2849532a050a09d805264e64f94220ed872804cf8021d094123a170430c643109047920a50c6813bc1e2013814852e12f948d4913854953d14a14b529c4a84acff4ef4eb04b04b45c9612900ba833043bc021cc8413a23c02e1cc410e80e3783a550ee0ef0ae00b763105c0076326050d84e45849941dd236136206800c931704030c8441220603bd0b0995088998cac33673ac1b53a63a73b832142627a00a8434049a8798ea4ee004b74ff4eb5244e14fb4b84fc47e1690e30ed42a42037f350c81ccfa8ed93a046ba93219048d24cb706c11e0a8fb93a051a46c83ea1d20126d309bc04f24b14784fe4b24f64e54f942c1630bd 0x597ee528157130372dd2010dcb75807b7f2de81742b61b05d0ed86c1754b63b04288210c42011a874dc53a057994c7182c15e3429531a056b006e46a06be6e34fb5a762022dcf186c14893375549006be6796e06646e167b0dc7328055a13d8ab6a3725e81a8dcb7a054be5cb186c1b74c63b04eb06a533e125cca8163a1d5c90a5cc681570731c60b06a3725281429310a042a10820101a959b5ad6e771d281569742c61b05d0f186c1a8b742a046b50d806ad6ba6b46ab6a966a6336b066d6b15ee53717e2ea3f66395a91a952f0098731053f89e2e5f18ec14ff0da8728045f43ee5c2011794ee4ef37c009720106e4f186c1b92c60b045f451eb56053e128431c60b07d90c42410dc4328054b006a06626a662863f67556923e4f01395fe2fa1ec4ea4f95285eb2ec1e63fa0075402055c0fea553182c14f85a13ef019eda8d8fd9f59fd8e98954852e95996b56fd7815ec5ed3a440a80b013da8dc73a05ccb186c10ea172269170019d99e99f19e18f1a819899f99fd8896e47fd3f92dd58d6a93997ad2e8031d84c1432761b047847814c2a2dd0e815220e6a9dc43a04ff5ccad86c10a9320804fe4372dce01b97c64b06dd3186c1329741a04067167c66d67e66436a6746786316756605f75fd56d16d3f30ff3f41614b64b70615b23632a643c36470f8cfd44bc4c098028828c2902957ccc88f5e15e00a1330479a8b943a0440bd0dc3208041e01e4dac030c84c107a36b37407b07613407912912f07c1fd019ad9819c19d0cfd3dc6439157d82989a74b93b057d0eb493fa36a0ed754804b8c8ad137a0a7532804d8405ef66c6703fc377378019ad9bcd847432650b04d917c109d9468174dc63a043b5d0a01019c18fd99988d99d8d99a82e42acc0b00cfe863fb329650a051cc063063d6216650f3329640a042bad93042c15b4019ad9858c59957f99898e97902d0c9559949d906810b9124b65c40b05d7718e81a8b653a043d4fcc21d4ca01016f98ed8fcc9d906810a12fe019858d18d8cbd6f17d98e98e58f58a54c84c90849ad380ee0498ee44a593323bb333b96c21b06e5b106c156433a5675a953c56507e732960b0422f22b82744cf94aec063d6255b83b44784773684a03a033a5ba33c0cdccea8063163463c63e5b75f16356246383b347747612226e37a52d12d54ed4e8c436747f37f3390d6c16b4df0df51896e423a937227b33b4a83ab2a95a6561018ed6d988cec91d4dccdd0e80dd52a14c4dfc06295ef6335b55178578833792e10b9018b98e58858a18ed8c97b96d123b23a04cec03f96e94a84a835e05e11aa00c730304ddc6b0afc2dc6cc2c94e4062c62f6376395ec6306336385b25ff40ec0df8480ed03fceb91c91c43f03f49a4dd54a04a16ac518cc880782ff729320a04e0cdd9580e94ddd4f96810f14cd4ec4852bd2c84884991e4a8d2889d4e8c38cdb8dbd3b4dee54b706c14a252a379018a589d8b57a58c18b18d17f18d8d3ad37b3ab0f90fa2663725a80fc729630a058f08428132d0c1cca2fa2e346c5b34b20b1849632a056889c96a080188d7e18b16ad7958a43e0c941e41ba4cb146c153737052c4350c70f987ed93a04be04bd5e0062262d6206295e26265f55a82be0f53a44680f23a54fe0fe3a706c294c95dcdf0a9dca5082812a93b32ab32b3623790b9364007520204ae006225a533d07906b0a873280406285f0) (cond (Nat.blt j 6) 0x48550c28143606bb64c32b0480018257ed7f87a07f67fd060849ccaad3e8fd15f1980021d51812321c01d95001539674cb65439057b421508601a8b652a057b57d9d6590a8106301ff9f99fbdfddfd9fe9ecdde5f8803194c416223f42a3003210305ca5ccf2d8c424157263527e1a6087541805df9da077a142936b2a242b36e5e7087421804a957bed974cac170ab9d7718a81541630b05c9021d042013ee01fc1ef1da14e15258c6816e901fc9ee9ef5fa9fb9e9dfaded9db55a55aa5cc8424100fb974043edcca012724b697dc63a056946badf718e814b5a8ed97a056896ac3b6dd601750c0d5a05ac6f1329641a04ca5946817331f622c2791a572d1ee6ae67e1f71a6754b93b0468c5cc07bc7ba7b87bf76277c7e05f57206fc6f95f96ba7226666fd33f0ec3b2652bee4f182c166e7194e8167a6aa2c9a14f4aa97fd881c86582c10a8721805ca09cc281d84680ec25d318ec1009753105be2a3b25e816a06fc0fea85805ad1bf47914864c2c11ec0875218053cdd770ca8116701ec1ea9eb9ecddadcd9dc1ed1e8dbb5bd1ab8d4a3399c01f9bd43d17a4e99bd9bc18ec38c4f44981b82a5cca010f839bb5b8c36a086010ea8218049097421804371086015a5a8ec94a06a371d28100c942705d318ca81921c60b05bb5bcdbbdbc407a377f72b7a97657607787a86e90736ea0e96e26a3321960b051dee7190e8166313006100c743105adae5f182c16e1421760b050865c2c1421c60b04a638b9dc42a05d0f182c16346e9219430a0407a773377a7a173a77e77477677873573772077d6762760dc8728049a98917ed6c8ed93884a5af56d1ae5ad96d83fd9816dd88d6f1a9d6f43ec1996c57913fd7814857bd7c9e5a1d318ec1518caa3ee528166e3c371d02010dc742804b5bab97c61b043a81e20a5cc681849753a054c9d86c11610a5c6c153d84dc73a0613724e810b95e2411843a0076d72d7707286696295f86ef5e40b626753d06e63866a66c85dc73a057f4076976e72b76f6f172873e6320f8009743504885b98f896c124ef2b45b25e116d5f06b33b45bd4e20ea6394e30eb5e266b4b901d9ddb1ca5db5bbdc99cf17cd8c0031d0d410ec083d56b9016b5b63241ff6e43e02b25b05bf5ee6b13b25bb4e00e86374e10e95e06694b701d9dda97c96b0025d08810bc0b70af6e801ce1c81da02d57f42dc99007647607217707672e757d097432805bb11fc3c17d9acd7c19bd6a57f17f40250c8015fa435261759432a042ec2a1d4a010a93108061d7192c16543109057f0073c73673a6f773f6e26230e263a5750e35675fd0dc7438053b4d160a5d06810e74bda8fb97a052f84f09fe1f190e8101bddcedca9d07182c100c74130496684281a701cd1cb9cc9d85cc1ce1ca9c9dbd1ae9cdc2d95c41919c4adc894dc55bd35fb0ba678518c8031d80c162f22f5be6a2450802e89e94f89e57d10cad82c123a0ba5bb4e41730edb438047caa3710e811a2b94c61b047a8036dd0412bd1ed421329410a07b5fd92c113aa85b62b05d06d82c1541760b04ee82e0ca5506810b5b95c64b055b6a2e54e8113d532960b047b03b5d7710e8101bf5cc1c85c9dbfdc95c99aa5b81bd9af9b8d980a999c82955815987d0d814fad8b186c15e90a866600cb60305985ab41d458904a6732c60b05ccad82c14a20a2b9dc73a042aae5f196c11bb1bc3f0329751a04d12c570b75c61b059f44d153724e81a8b753a06a2dd528100c753505509d86c1b9dc75a043b550a01edfb95a0406f26f66b26ee6f562f27566267b52f00cb653046b18c58c94b18d54a941ae1af1b0639122a84b62b046c44819c84a445aa5a87c6e980b9732804032e5d4101badba5bc5bbdab5bc18b58b94a14ad6d18c650ad86c1 0x1064e41935061a8186c72806190183a060edca818b156c56e7be0a7421805d81d85d89d8dcc818e45b41c2a548601720b95c32b049a7b954a040842930b0418a4726733001932063f819377b7060f41833075420805fa14c1ef145d082814eb0a8510804700192b0639c18fa062b41933064b8192a060fc18616fd736737738739728060b418a656156306090c72b549621a04183d001923064c819290639418f8062ac192c064a018e0063901931060f4183f6fb7347357367377266250629018b74b7876930b054f95813f94fddc5dc0ff1c88183b849621a06165886810a84108043b614601741c30b0505d882813ffb1882411018230a854180614a4c2c11f3119cd8c80064996a01e1edd94b0c2c1417520a040063d418f1062c17c018fa0648c187d062dc18fb063a818fe0649018b6062c818f32fc0a22fa5f74f1532060bc49c5fcfcc9b8198fa858018c188018840416e2987610905891de5f95f0629c1874876dc3b04bbe1658ca81061cdee3fb18c2412ca7603ea6ecc74210904187285dc74a04484432206e008753107194c424110077e853961b0509d4c681875dc3b05fb19887d403e65ff0b66a80178418eb061b818ef062ec18a10638818f4062a018ec0dc852804186649acddadeddae801d9080100c764705cccff9dc885d0c28100654230487e57747e9854dc3b04533e7f600c74030614f102c10621c6861d710ec10018b1063941864063a83b9f99dc9d94294ef1df549d0c68177b17e016d418e3062fc18e8061f018e00618876a876056a697a31950c241217530a0594f102c133576da85dc4b041fcbc40061f418e2061c018b5062c4183d062e81877062ec18aa062f818e4061d96c018e32bc0622ba120217650a05a89ce83956d92c13c4ea401d88081cb962090401d884810ea8728048a4eb84e98d1fc5191ab4d940314c0c17ea721930b0418300ed97280696e5ca81876943b061db10ec10eda528040250c0c17be216430a05ec61db712c139d67b00764220616590a810a5fec643905bcc28e1d2582c1114caa3b19681533654c30b04501e8de9e152582c1521740b0429085d502810a975280765d50e41019cde95a8a977192816740a542180612594a816686796787756ad67c77e00187106288183d06290187b7fd061a8187a061f81866060dded89f31cc842410e87ae5f83305e80eda81804cc8ccccd2a2e5d281a8b975a04a6697a96a27f2b96ed3b05e99a8818244ac3f16a34ae2057eb2a266a07d0a5547632a04ca25d30cac16710a4edfc97a04ca8cc08942f8284290295ea02991cc0061d4186a06185dd9f941d086590281096421804f203c00061c8183e061dc1867060e9dcdeedbe01c419c1e0c981dc2e99b00061dc18687f0060a8186e060f4186656a464a8b932a05e85eac02a1d9412be7e419fe928918cbed19932e12c03190c41ba8643905de83a90870c2c10864218041dc1a9ed00060fc18230619c186a061b1fa41832060d81cc1d052bf76b2b50098643049086432805fc9ec5fa81d0cad7d5486a2e50a8101f94183b060c8825ea8aa8b921a0407fc060f4186a060b0186006191ff418617e3060e418304684694ae46646733d0fe87280438c2841d9dd085ae2f900eda8205df49439c432109050d6db710e8176f2b5321c40b06d8f102c17a2219630a05e8c0060d41860060cdeec18387f5060e41828060f1fc94d50bd4a1db56dd6e01c19e8c95cc4cc4ca01f88e01f58c1f9ded0bf5ec55adba128401d0848123600183e0609818607b9060881836060e9fcc1837060bddad6d59e03faa0a010fea848041f8da1dccb2a72aa2ad4c84241c5321090402d50dc1b6dc53a058f2d9314ec1a87b54b07fb7142417a67a3b63c50b05c6210018337fb060ac182f7f7521060d1fa0182c06090acea2d0ca8100cb43105ce96a19ad0990a071ee2e1b65dc4b05eb32d94c241076542805ac10f50854c2c1b65c32b0542b800182b7f3060b418270608dfbdf8018247fc2762792b15a26665a306bba8753904622fba8543905ebf2d90c241))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x4197066c4693e91c0068ac19a6067f01a230689c19ef067cdf91d7a21ae0098541050bea16e52c15a1b643219051972e50ca410c19241651f80639599de8179d2dcbdcf914e590a81001a25067b419fe0668019fd068841a27066e819e977c064b4192e00edc4504192b00c641304192d064b819a4151b9da81d9042014b4fed410904193806cb63d41b053800065e819ee067e019b4067ec19f7068801928064a8fe41927732c41b04192546f5be6a13f64e7060a09061dddec82ca4700019fd6eb066bc19e1067b819ff0679419a9066c819f6067d419f9067f9dd06800150c88142a667062c17c50841868b6dc94a050e0946909643280519418f752f5ba67d46b0648819230609003250cc106492a310ca81653c41b061d650ec17730753108060a58c6814660019eb067bc19f4066a019ec4791a2427063c418fc065d25d7712c14791390019f3067c819a6067882b82bc2c01c97c5ea17081b4ffc1c0fd80067c019e16be067a019a2067c4197e065ac19a5067a419b8067b02872e5952417a67ad72d06494fd9d985c9ea135af6725b97f9a8dc95a0418a06e176300c654305a90032551c10075420041864060b83721ce016ab3e2141829832941b0418ec6a6063b818f1064cc18e6127839642a04215082016610019616b4065ec19bf6b7159ad0dc18ee651c40b061d7106c1327510a040064f41977066ec1dcc9d50281071654c10b04c9d04281064a61d3706c10019bd066b9aac19bf06694193877606e6a4063cdcd1c915f91bdcd8816a5a124f9818351f0663064f8184dc0192100b6545059c11b1ee4efcd891dcda4ef8eecef40065bc19bb066f01970066f419ac064d819a3066cc19b7063c4f89a881e01e41e81f1cc96ec1f553718e81008543506e5b552c13d9e9dc54f10c9486c129aa866fe578469730a8b972a0458d5eaa2e5ce81371060b47a32d948641064d58367063e19a19ddec5a98ce90e594a810019a1066cda80192d066a819ae7697706f000c7633055c58d018630c01d90c01060b1bccea018326a16a20019a7066ac19b0064a99f419b10659019a80dc654805a859899c5ea9a819c81827060c19bdbc4ca90dd94a81437520a061db706c1638063d40066a81972066999e019250668819ab7617686e872112d198f8556a7b47a667d061d9eadb95db19f002e595410765108059e72e54424137f061c9d9c18a87e9060a0006698196e065dc1961066a01921064edcf40190c881639a9dc64a042a50ca01b64c63b059a418b86f96e90639d0d1bed0d4192012f5663a81241e13aa3a0129063e4cac0064f019a1066881974065a419a3065e4197d064d8197a0659418fc79f0600610620fd983805bdc18b45a05e6ba3210905691b7fe66673673573e73476012ea1d82416e5062e10c1bdd0c87944ac4846c47c06d46d803b65d010628c18e73aa3e042d33906384e881862060c8ce8eacce1accca00065f01964065e01974065e8192a065f81931065d41960065f59a818f773373b73d009865305cc5cc1bc94ed51f846c73b3731ab66c062d692e5ce81a5b973a04021d80c1876c10b040290c9810eda5380402194181062f8e8465f777e85a420a04182666600421010476adc654109041d950e01426063bc183c001971065ac1967065c018ea17f726321610b059c81bdc91c8c6854973b05d9cc9d506817ff5aa1f17f2859643a057fc18200e70a5432804006594196106391c81ca1ca8183b6b200a854405cb818e7060d1fb9a8c182d00193a064881963064fc18e2065a1bf9c99ca1bf5bf2a7718e817e57be5737e27bf7ed7fb060ad8e5fe5dc1fe9fb1fadcb018380018f90659c1938064f4193e063e818e0064a4192d06584196600fed970661f71ac1edfd98a043f6616010fd98480558003fb25c15a5634061b02f9e4ff46b06198186e060f1ca9d8c18b30e3060f5d9018e656e4b3b64d32b05cadd91394f7e01c276836357113e001936063c81925062e0193e 0x106c80032980c1001b2b06bebfb658241001b3606bdffb258241001b34068d0006cf3fae58241001afe06bcffb618241001b2900c860304006ce0026180c1001b273fb001b37fc9760904006cd4025d80c1001b351b6001b3406ccf261d8241001b321b9001b2806b90bec006ca81af6db9650904006ca01b24063b4006c901ae057c001b2606c8818bf001b2206af81ab0001abc22c001b2306bbf6e58c241001b2106bf418f0001ab906f01fc41b4006adffb548241001b21987520904006bdc1ab3069a0006acbfb584241001af706bcdffc006bac1a7c001aae0f9001aadfed310904006aabfb0c4241001aeccb9310904006bce61cc4241001ae12f6001a6afc32109040069a1ad000699c5b8006999ae8006995bbc0069909a400698cbe00069881a23001a61067cc006980ab00068fc19a9001a3e27f001a3d7432109040068ec1975001a3a068f80068e4b8c006af41a7806afc1ab5069fc1a7206ad81ab906a9419f12419be060d1585bfc192057e52b068f818244958d5bd5c04a15913c41a2b642c50b07f1908641066eca9fb5ff1ac10698818e0068b81a347f057056a57339dc4b06088006ae41a7406a841ab2069b81a3406ac41ab506ae9e9c1abb06aa9bfc2841d419ed21eadac018bfb96ed5b041d94c2017f8062f3fb54c2417f6062e819e54a65a7068dc1a2d7e1466068d02a5d0a01063e25d354ec17fb1fb566574067aed8f146c1001ab206a8c1ab406aa81a7a06ab81a6706aac18af62a6f807a06e532060a48d4d564565672268234561067de5f719281068bc4d41a2e2559d58418267f9a8b954a044081a20068841823068901a26068dc1a27068a01a29001aa0068a81a6406aa01a7706aad9b12d40210c9014ac06895ff5bec19f8066cc0069d41aa506aa419ae56e004320204306881f8959419a4542610b05ebc0069ec1a3f06a8d4a81a31068c94c81a225fd538001a6d068f81aa2069e81a25068c1ae2d970c2c127d429650a054cd5a0006aa01aa7068d00372a0017ec062bc18a15b17287fa065c5cfc19277f97e00dc87480418e60639d24ba5a308077112125946814321770042102040068d41a79067ec1aa100c6515046067a56821d7706c17aa064d421aa500068c81a76068901a25651c30b058c909d442811f93be0019f5068bc1a73069f1efc031840c13451a506885aa21db0c6c1a85c32b0509d842816fc3b962c1f4001a3d069c41a2a069b9ddc01d4c90125f8c192b3b71f246462a067a019fc0019ee068a01a6c7b86f60628002a14d41060f8021d4cc10085322051bc0214c901007532205fa5bd1199fac1ed78419f61019b87bd653c10b050f509d4c2813af0019e60699c1a337b0065c21cf706c14361019e10a42108054e292e54a817ac005c8182a16f3aa427310a040068b41a3d069841a6606781ccc1a67067e81a3e7275e9005432307150c8641f543219042b02d5e9fb73d52c110183e7fe7247330638c18a30dee9ea0183d6e47a4725987521904ef02d02d42d9bb419aa001a303fb3e50ac0ad001a2d068fc1a36068981a3a72c067cc1a37066e41a6006889fa85bdbc71d0c8641062e4372f0618dcb9df90d50cb146c177c7a31f94ee065cc0068ec1a23068dc1a33068f01a3d066d819ff067c01a347e7062dc2b9ec818bd77e7a24ed7b40a65ff065fc18b30678019bc77c066f8031944c101c9c1a31068d419ee068c819eb0ea06b74f08543080454a900dc64404037251014a50f102c1001a34722068d419e2066bc19fc068c019e9068b402150d017ec0e47aa1b6064c045f36b6060f5d6150e8106395e9dba401d50c010fd6e4774062b41a1bc90a519c1b01870064d01a819366ab065ec0068c019eb068b1bf819f4068c819f8066ac384884192d7e906592ea1d86417764bf3ab7a84320a9743804025d50417018eb0b12fd09b80182a4e83b342f3ba42e42c0019fd) (cond (Nat.blt j 10) 0x40078a4372e9201001deb00da945040077ac032a51c1001dea00ba945040077d43b6e1201001df20ecb848040076c8372a1201001db60dc984804023500a9842040077ddcb00076ac3729d201001daf0dc9748040076a4de00077ec0261d1c1001df90098745040077dc0261d0c1001ded076a41d26001db700db64304007788032d91c1001de00659c0076d01da3fed9649040076fc1a7d001dbe070880077a15f80076e13e80076dc031d90c1001de6009764304007798182f001de507793261d9241001de3061940076e41d7506db40076a83b6d5201001d690dca548040075b437255201001d670dc85480401ea0a9854804007594371d5201001d68fed6549040076b41da93e3001a7e0076546040069f001d95081001da5063f40075d83b6e8e01001da00dcba38040074e403724d81001d7d00cb93704007580032a4dc1001d2d06eb40074c837260e01006c402a60d81006bc02a60c81001d2c0dc973804007498ebc0075e00261cdc1001d760098735040075d00261ccc1001d6a074981ca6001d3400db633040074fdfb80074f81ca3001d2500ca633040074c01cfffed9639040074ec1cfcfec9639040074e41a3b001d3806f900075801d2cfdb9639040074f81a74001d3f0098633040074b9ce40074b4eb80074f4025d8cc1001d3d7ea001d3c074ef261d8e41001d31073b41b3d001cecfeda5390400738437294e01001ce8fed95390400738c37254e01005882a614e01001cbd0dc7538040074b3261d4e41001cbefed65390400748c1cff063f80067d001d94c81001cfd072e41c2d001cee5e8001cf90dcb438040072d7fb690e41001caa0dca438040072b837250e01001ca80dc843804012b0a98438040072996c40073dbe61d0e41001ca8fed6439040072951880073b01ce8776001cf09875439040066ecdf80071e0372a0a01001c7c0dc98280400fb00a9822040072f4372dca01001c700dca728040071d03725ca01001c6e53d001ce00098727040072d81c7206bb8007280036d88c1001cab00cb623040071c4032988c1001c7c071affb658a41001ca706ba00072c41a2f001ca100c7623040072c0025d88c1001cb0774001c390dca528040070f437254a01001c373b8002ec2a614a01001c360dc7528040065c801d94881001c6d0edb428040070d7fb690a41001c300dc9428040070a837210a01001c6f0b984280400ab0a98428040070993dc0071c41c6dcb96429040065851980071ac1c270628400708c3724ca01001c640b983280400a00a9832804006fed6900064e0183f001c6a987432904006fdc0371c501001c3e06fe81a75001c35069dc006fe81bf8feda61904006fe8032984c1001c2506fd3fb658641001c3006be40070e002e58541001bf8cba961904007094032184c1001c3400986130400708c031d85c1001c215ad001c310097613040070c48840070c01c2fc987619040070941be1065b4006f83fb594641001c250708418fb001c2106ef41b30001bb70dc741804006eebfb590641001bff06fec18bf001bfb06edc1baa001bb30dc931804006ebc371cc601001bb2fed631904006ebffb18c641001bf506fc4196c001bf9987431904006fbc1bab063c4006f803b6c8601001ba10dc821804006f982e6086010000000fc10a9821804006e87fb588641001be606f881928001bea987421904006d881b7c73b001b6106effb70c8641001b3f727001b3e6bf001b3d06ee818f5001b3c7a5001b3bc98321904006ce729cc8641001b37d97321904006cd725cc8641001b33007321304006cc41860001b30ed6321904006cbbf18c8641001b2cec6321904006ca81ba076c001b2906eaae58c8641001b2706eba1d8c8641001b257e4001b240659c006c8c018c8441001b21061fc006c83d94c8641001afe063a0006bf4014c84c1001afb7ff001afa06184006be4588006be29d0c8641001af6061e0006bd5ad8006bd3990c8641001af2060a8006bc44d0006bc2150c8641001aee754321904006bb1bd4006bac010c8541001ae90649c006ca01b22feda90904006d901b2006a90006ced0fc006c801afefeda609040 0x4292b065b800a2b4286d00292d0a4a41f2100292c0a4a0283600292f976c10b0400a496e47042c100292d876a90b0400a290c86982c1002928875960b0400a49a1ce582c100287e065d400a1f4c86182c100287b0a0e800a1e81ebe00287907ad000a1e1ec000a1dcc85502c10028afedfcb8a0400a2b5edc00a2afb3f662810028aaedfc98a0400a296eb7262810028a6067fc00a39c1a2b0028f00a39a6372de8100287fbadc97a0400a1f6e3725e8100287b0688c00a3a4287a98dc97a0400a38828aeb9da86a0400a1e7b7f256810028ada8edb5a0400a1ec28b7a9dcb5a0400a1c2eb72568100286eb8dc95a0400a1b1bb400a1ac1f2d00286a0789800a19eeb71d6810028650a1f419b6002864b8dc75a0400a18aa371d68100286098dc75a0400a1d81df600286ba9b875a0400a0f6eb72528100283ba7dc94a0400a0e41f2f00283885dc94a0400a0d2eb71d281002832b8dc74a0400a0c018ed00282f98dc74a0400a0b69771d28100282b7a1002862079dc00a0d1bd800a1c2e719528100286ba5b984a0400a1d41ef600286aa5dcb3a0400a08eeb724e81002821070d000a0829f724e81001ffe07acc007ff6d7724e81001ffba5dc93a04007fe657724e81001ff785dc93a04007fd5d7724e81001ff3a4dc93a04007fc5d3724e81001fef064e4007faa17720e81001fea0a0881932001fe907fd2a771ce81001fe7066bc007f9a6371ce81001fe4b5dc73a04007f8a9771ce81001fe0062e8007efe9371ce81001fbd062d0007ef15371ce81001fe5a9d973a04007f8ea761ce81001fee073b4007fb41eec001ff9a5b983a04007fde92e60e81002821079e400a0821e5d0e81001ffe079e4007ff41ebd001fe307cec007fbe96e60a81001feda4b982a04007fdc1dfd001ff607bcc007fd41f23001ff407ad4007381998007db0caa58681001f6a32a951a04007da018e7001fed879651a04007d941822001f64065b4007d8dffc007fa01dea001fe706fc8007d80ca1d4681001f3e328741a04007cf0ca150681001cad065bc007ce41cac072bc007ce0197c001f37671001fbc879610a04007eedda084281001ca56f7001f6a00fecb704007da41bfa001fac00edca704007df003b6e901001f7a00edba204007ce40372e801001f60668001f3f06ea8007cf59ac007cf01ba9001f7f00fcb9504007d8003b6a541001f6e00edb8404007cbd3f4007dac3b6ea201001f680ecba8804007dcc372ea201001f2800dc98004007db43fae620100ea403aa6101001f3f00edb7604007cf403b6dd01001f3b00edb7204007bf803729c01001f370edba7804007d84372e9e01001ef800dc97004007cb8036e5cc1001f3c00cb97704007ce8186a001f3900cb97304007be8036a5cc1001efa00ca97704007be402ea5cc1001f240edb87804007b8c1a6c001f3700d987304007cd403661c41001f3300c987504007cc403261c41001f2f00a987104007c9403b71941001ef000ed96504007bec03f25941001ee107aeffb6a5a41001ef100ec86504007adffb6a1a41001efb00ba86204007acffb69da41001efc07ac7fb65da41001efa07abbfb25da41001ef807bc3f2e5da41001ef607ad36ea5da41001ef407acb2ea5da41001ef407a9ffb61da41001ef207a93fb21da41001ef0fcb876904007bbbfaa1da41001eecdba876904007bab2ea1da41001ee800a876304007b9802a1d841001ee407b8ffa61da41001ee207b87f261da41001eb700edc5504007a9c3b6e9601001eb10dcba58040079a803725581001e7e00db955040079f0036e54c1001eaa00cb95704007aa0032e54c1001e690798ffb6a5641001e6700da9530400799c032a55c1001e6500ca9530400799002ea55c1001e6200ba9550400798002ea54c1001e6b0edb858040079a03b2e1601001e280dca858040078b037261601001e6d00b98520402a900a98560402a700a9852040078f5aa00079a1df80078883725d601001dfc0dc8758040079b40261d5c1001e6b0098755040079a40261d4c1001e3f077ec1c78001e2900db653040078d1da00078a01df7fed9659040078cc032595c1001e31071d80078a8032194c1001e394e1001b2800c76500400788c03b6d081001de200dca42040077fc3b6e9201)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x1063d418e9061d5595074c432a058a42d4193363c1418ac0aa8c3710420100c641704206089ca56901cf31b21b11b31630aa8c1cfa5300a5b14941dbd06bbc4841d4293407f917cc1a6f07eb41fb10a2060a018a800187c0a0e81c0dd83a04a86073e54bc296b524076f01aee1a71b60740a4ccb07f8dbf9cd01fac062e42841fad0a1901faf7a7062c018bc060b01d21062fc0375063c018e406f06aac01d084c1369742c31b05cf81c6c6fe7250a5a0394283c0075422045081db806ba8292f0c006a982a75061d8052900eca80041941fa5077bc1deb0a7b828200a0f41825062a40005421305ce1498d89be0db58d41db206b901ac292aa85dc3b041fb907e881dec07ed818af0a7ac28730a0e818ad062981d350608818b5014b81af606506a84dac29ff007432004186106be8021d504156d075a801d9098162c06aa81f2d5f83c1ebb0789c1cf30a4941fb523a103c82e9791fcdbe81cc29f72a8077919530c6c10a1dc215042010a2901d760029f90f9201c0a94be71950c64107eb89067fc40a1d01de0a8b542a0429f2b54dc3b05bd00064860a54c6810799818240f16f20a95428041fa101f8db996e990f146c107e883a01d0c42010a8f58c7142c10a1ac18fb002a3206ae01d7d0b000cb541041e5bad50b0c6c1679002aa50a9ffb6bf26c1002a7f0a9f7b6bf1ac1002aac0a9efb67f1ac1002ae00aab36e7f1ac1002aa20a9dfb63f1ac1002abbeb8fc6b0400ab82a1fb1ac1002a7aba9dc6b0400aae82aa20a0c400aae42a740a7b400aaeae1f71ac1002ab807ff400aadc2ab6065cc00aab42a690a4bc00a9a3b6bd96c1002a66ed9f65b0400a993b63d96c1002a62ed7f65b0400a9a6ea7716c1002aa50a9c428af002a66ba9d65b0400a992ea7196c1002a7c06df400aa9261f196c1002a3fa97b65b0400a9e02a340a3f400a8cfb6bd92c1002a78b96ed4b0400a8e2ea7712c1002a740a9802975002a77976dc4b0400a9dc19e3002a380699400a9bc2a3b062f000a8c2ea7192c1002a6806fc800a9c261f192c1002a6506cf000a9a02a6407fe000a8a41dee002a6b0a3f400a98829fe0a69c00a7f3b27d8ec1002a3ecb9f63b0400a7e7b57d8ec1002a3e0a8a829b6002a630658c00a8a01fa4002a2707bd000a88829e40029fbba9d63b0400a8dc2a23b96d43b0400a7deea718ec1002a2f06e8800a7cc296e002a36987c63b0400a8ac28f30029efa95c63b0400a886d9718ec1002a260a2ec00a7f818ac002a2d987c53b0400a8982a220a0b800a7e819f3002a29987c43b0400a88829fe0a4c400a78aa5b10ec10029e1a95b63b0400a8881f22002a2107dc000a8842a20065a000a7e829e607be800a6eeea758ac10029bfb64d52b0400a7d429e107f8c00a6daea718ac10029f7987c62b0400a6c6a5718ac10029f3987c32b0400a7b029e80788400a78019e40029aca96b32b0400a7b4287e0029ec0a1b000a7b029eb077e800a7a81ef50029e907bf000a78c29af0a3b000a7a0183c0029a906fc800a6a01c270029a7b62dc1b0400a4f10cb706c10029bb0a69ee5b506c1002938632c71b0400a5e6ea7186c10029ba987c61b0400a6bc2876002973a95c61b0400a6b01b230029ab0a08400a4b6ccb186c100292ba32c61b0400a4a41ff7002928832c61b0400a4981b24002925632c61b0400a48c286c0029220a0c800a688297e079bc00a5f6e4b146c10028fe07b8c00a5f8297a06d9000a68e1db106c10028fa7a20028f90a2a000a5e429750709800a5b41c2700296c0a49400a3d41d220028f4073ac00a3cc1eb70028f2432c31b0400a5c4296d06cd800a3bd8cb086c10028ed07eac00a3b10cad86c10028ea432a91b0400a3a14ca986c100296c875961b0400a5aa1d2586c1002968873961b0400a59828220028bf0a19c00a2f81ebd0028bd07f9800a2f01ee90029620a5861da4c6c10028b9532861b0400a2dd0ca186c10028b5432851b0400a2cc19bd0028b206acc00a2c41df90028b007b8c00a2bddf80 0x1064b2e53b0ec10028a50bb06ce0907bc802387ee169062808f8af87908803b650e010a2cc90c80629ce902928a7b942a041eed0ab90ae006bd063c869018f10ac898cb102c1732c40b041ee206bf01df10a5d82d4fe8acc1a26532640b041e6a0a9f949cc428106c841cad0688c7dc03fa06ab01dee0a9f10ecafc6b42834005802b650a8d09e01e2b07bc9fb829f117e061fcfe4034293d13f13b0700c187621bed8d40321504100293b6ad13d0a3c428bc32dc10a048a03b64ca011f80a08827bd065e0b701f7c0029e00a7c64f718681102b0296b0a5f819fb0a5e47a45ddbac02272aa7bd22d1b36ad008632604296a0c19740a6f429eea8dc62a0419f80a5a00135007610204607dd406fc6380a4c44cc4bc18eb7a200dc61404196f00c7103041f723fb00c651105ee8185108009f8c1f3726e3fe1bf00292c061da615086416f612d1a107a3fc40183b7f9097e0297f0a3b429e00a9a42a7c0a2e428e2060f40061d1fe4186b101ae42647ba16a069dc1b310a8530804283a537420a041aab07ff45d802af73607a0054202042837115c01c7307fed8752960b048f01b1ed45985954dd90a81069c42a61006e819e60858cef819f36630a1ec1db2077c028f2067d429f9019edec82ae023b23c853c41b041ea9076c0258c82010a8f429ff532c10b0406773428fe6705600a2d019ba0a0802a690a490287f0a95328042a201eb07f99fac97b300c3103045c8258c42013bf06ad5ee01ea306db01ba1fb192810c1c670a0d81abd2fa7aa066f654f106c100ef1bc149d0c28125d658ca81078988b5d077ede984dc06672300a2cc1eff0a9610804fc41a4f9469c1f380aaadaa04dc28301340076436041c6006be81e640a0c000a3c9d8401d50c8106ff06a5ec41ff36a566716705431080429f31307a6736062d04f86e09a01c3d065527610a042aa606206bd80276061c428e80a7a03432760b0428f307fbc1a3b0a7c01ac2af507fc458c8a1e8c00a2881826060a4ca41a8287a00a543405ff4294c8201003ad4ac3a1913f6640a8941a390a9dd87be7ab5868dbc530a78828b70a38c29e31801d8c801075bd406a882af006c901d77073881eb10a0943b65d20106837f975dc3b065f719681064c81931061fc1930014984e910a8801ffc0a9c81a34117b819ee0a2f428e807ab41aa71b00a8c83061f828ea0a1f5fd9fe41eac0a2d829ba0a0fe0e594a81067bc2827006d098c2a650a2d1fdc192f064b01d71002fc01950d410609c6064bc0290c901064067f430a38c1aa21ab0a2b828af0a8b419b77f4061e429fc064b0021d4dc1001fb306352511eee5cb706c11418760a38800b90a0a428aa0a2fc1fb1071c83b65d6011ac061d028e00a432080551cc8281067d9ed0016f2fb1a47fe0a9bc28bf0a743280428242e0068d42a65549632a0469828bb061bc00e32dd802a58ca011e8004a1e981ebc07cd419760a39805fb6234f306181d9dbdc1df01ec0a1bc032cc4c11ef07ae87c05e0258842012c2a670a6a47f852f324296f219dc2a3d102a660a9881ab6078dc1e2f0a8520804287d0a3881bfb0a3c149d042810778400a1b829610a7a829fd1780a1b029fa002e802a5954162a0a96308044dc05260a98001950cc10a2cc1959bc2a3e0a8e81aae0789c1fe40a2edd4b0c6c10a3a01bf3076e99bc2935005cdcec781cb1bac18340a30a4175069b0297e078a4920df828ff07ea690acc6c1733071f94fe96e5d28100a542604294842010a7c429f20a4d82a2f070e01df00a975480419aa975c31b0418ba005981f02aac0a68418ed0749428fa0c4b01fb65fe0ad06acc60a1b428a207dd044e614016507b0aa842a34071dc29a0063b01d240a3e692e5ca8112a07ed17f02ac1ab110286b0a2801f72547210a0538e5cb0c6c1013dc1ee6754c32b0429e60a1f059c03a407a237238067bc19af0fd982804e90de8193d5ef5e85e0) (cond (Nat.blt j 14) 0x5ff81824061cc187b5ac767065b42bb80ac8c1a6f2eda54b62b0428f50abe028670eda548042a2246a749610a04ba4ff4c9c19b80adac1ff44e94b586c1069b0c8002a149812a0749310a042a2e1bf4c1de51fe4ad0168dfd1ff4186c061d19adaf5d8019665695a1061501d2e073bc2af307df42b7c102b6907ae42b671792e50a7f420abf02a750ae8829314a117f326077b01cf706fe09e80061ac186c061cdcfc2a72a42b61b042a701764a2175324278073d400658c196d07c5665a073d769061a4187c5a20ad9c293300a8524045a02a2906ae418b00c19ad00752130429f80a3a41de73740acc51f0c841cf22751721790a00698c2b30076ac2ba2019959b429e556357b57d06198186e060941c2300c97570489a5d758ec107fa03063ce1cf186c10778c1e7f1752fd068fd1ec2a6a0a9a4053f06188186a062a02a5cc60100c973704bdc2068f02a6714182901ccc183f171a4b932a041a3b076f89c0021c84814af063f4be87b91f40060f01936241bab0778c1a3bf653109041db31ec97dc53a0405726aa0c6432805ea94d55b55a5cb1ce18dc1838064c9e9c1d2f0afe829ad0074322040321d1c100c974704c0ade81ce00ac9e10b186c1973c61b0461c1bf0975d64b042b2a0abec1b2f0adb41db9f6542190550b182c11e187dc54a040060b818367220702650720acac4ec00a3dc4b41baa07b0778c1de21f307790053d5295636a6060d0183f2ea33a3300698ddd48865d3186c197c654a0418fe0a6dc2a68079063d41fa91f0079981ea497dc43a04b8d2c82aac06bd48901aaf2028ab941c60b044d4cd4292a0abc82b2643d013853892e06dc6cc6c84fc1aec06cb01b2b00ed98204dcc03fa610106ba44f01efd1b40620a0cd7063acc6f76f0075c03b65ce0106bc1bc429294ab061805060e0c94cc82aa700a8322041a3a0a6a80294c981066d8fccbf84bc28fa063d81aa80abfc29af9854109042aff0700a8ac18630abaccb8cc428a3401aa00129c183c063dc282e1af1ac2f02e327e061bc183d0659c7b47b8cd8512e975dc2b043a02936082a2007ba029a63f006a8828fa0aa881b2f069f028bd006b41ab400654370401e91a7063b828e50a6a4287e0829a30bd0be0029f6062dc18762750a5a828f306bd42ae50a00a50a10a2e40071c43843b818e40a684308af418371e71f50ab94287c0a5a4287e0a3c806b06ad0a7d018b5061d0be8bec2a7c078d429fd43e0ab909c87d02af4064d02af60660abdc2ae30a88c00a7cc18b4061cc1c6f0bf06388297f272063bc01d50d810075426042af11019602f72fa2f80abcc2a7973f781e320abd0010c80c10a7e429ff07ab41f2a0aafcbd4be02b210a6e5ea7b953a04efceac28ec0a4ad0f10e47b46c19e400a691aa018ea1037194e010829f60a5841e2e4792f4077d0182e2703e3064e428ed0a2c01b22001fe20a3d91ed0d8ac06b4182a01cb829273e10a5b018e407f8428f50a5f51e8acc182d1bd4380a3a029370a8c829360a4ac18af0029ea6ef17e06abc28e70a8bc2aff0a8d029f52c19397f82ae26d060a019361ab3243270a5ba10e582c10a49450c1d50c2010a5f82ab60a5a42b230a9cc29f72320aadc29a20a3f400a79c0190c8017bb1e6142ab60789c29ef0029e506aa828e23b606ab1ba85d41ab50097437042f83d028f90a54308042ab20aac429f20abf806e7070f9cca442c10ba0a4a429600029e00628418601700a7b02b2a067848fc2d02a6b06ac029e92e707884017316f0a90a5c4184989fe0b95500c210204183222a0a7b02a7308296a0a9a8bc4287406af83b800a5bc29eb0a9c89802a2073a67617123c24292512a077f8b8021af31c8c88400aae48fcaf59801a2c1bc0aab02862072ec29300a19820a2ac3847076f83881f3307a8818fd0028ba23e859432a042abc06dce50f706c10eb07ca5b942a042b21 0x5f07bd028c2a7d0b1e41ebf065841eab074bedd718ec13290975318041ebf12d0672f801d958c4ca1edc1966471062ce63195281068e41fac754c61b057a0193c31b001963065c01976068f41a6c7b4063ac1920061e5fc5cb83b6616014693b13386716b51c193a5a55a3008732005290fe578c1c302253fb56a06cf403b61501542861b041ea55780d1a11b418ac062b890798cca1042810049c1c38494b007ad332060c0db0193c068d95ae60f182c1983c61b0663190e813f3548732a04f0b3e81df0061e4946b141da4073e549d3fa613186c1077a80210840106ad019ac33298dc32a040068b81a61060a10860c2c1077bc1ded0648263710a81064848066a01df0218430a04006090d801a2a0af805063f53fd0a1cc6810a54208041eb2428310a0404a206080192c4f2984c63b041eb51003e8067d663710e812ef01ff0192807acc1ea9528431a0696dd0a81233016fc24721c07237f80649019fe5ef4b9985c63b04b96617186c10afb01c343bf0a15a2063ea63714e8198c653a04ac419e0001ff76ee6fe7267707797f37f77ff063fc1927067e41a23068b16e56e96f08dc1be4070903e90803ec3b60ca010624314635019f53c2be7a54b63b042c3306fe82c380fa85480402a551810b0ac2b2e0abe42a7a07cbc1e7d069f01a7932932a0af946b0bdc2bb9b95f63b0403614c41502c3754dc32a04aa4be42c37521c60b0570b0d01cb40095427041c221ee33b0adf21f714a810dcf46f01f0a071d42e5c860100797ed54a041d73a8fe97a041d730019e77f00a5fc2be806fac015084812ea0b0b82bba070d81844c41a6d2fd3262eb1fa0b94218042bbc0097427041d6e97dc32a041d6e0759400679419f84303fe6ea6f273c7657bf7eb067bc18eb0769421c186e075c01d6c07c9c2b72075b54c14cd2f01d94f01a700b0981a690aed0b9c2be30aee4b982bb60019e4067dc1da4067b980b0a4307786165d0e81069bc2bb30a9d90c81ca30019e2067d41da2062ddef1fa019ec6e774c653a041da5069a01d250aec42bb0853960b042c21073f80066fc19e9421960b0418ab0768019f14296ad73573e7b87e46e30b0e01d670bb075bd950842410640aff81a680aeb02ca50aeeea1f192c12bd0aeb41dbc521760b042c20071d448fd9084241943c60b04a941c3587dc42a041d60001fb56a66bc6bf72e733062f418e5063c17d9ec418650c62108041935065a87d62b042c6407ebea1f18ec100a8757050d50b81d320b1f81e3928dcd39c02a0c9810a9e43789e65d7192c11e907bf81ab30aaf82abd4ef18f9419ab06bb82b804e40ace418b6062f818e9066c09181f220b1c453e4060941e600c2bb44eb0ae80f8dfb82a5d4e01502c29076d42c79076e42a624c2af30018b4062f1c942bb1859742a04780aa01c3f002c740af881da44770018390618818b1062e418e4075e53a4ef82ab70adec2ab84e60ad842be70aae807a47b0721062c019aa062a81f36550077ec1e32859732a04a902bad0680a9c20a5d4681075d41dae078c8031cc541079d0031d0441063a470b743280420add11d45a41e360019a4066dc18aa06e9c2be50aee81e31542760b05094c4281075c1ce1d4f186c10018a00629818ae06680d90031d0d810ae841da90adbc01d4c8c1325410a05eec2ae1751c60b042a2f0b19807757a80628418a9062d16e9bc8abcac25f190e811b2070b02e5d4a010b97548041a7a1ab07df01de20adec18e60aee42b7c468078a01a2e974d63b042c3f33b065a01d498c067b770061f002a5d4c1975c63b041d25079ee5f194e81064e4cd88a8180007dc199d9dd9fdba5bc9db1de01820060a41878062801972341d44fc5b0de81eb44bd4e01829290abfd1a430aecc7ac2b61270082b730a588bc42b6307fdd0d81ac2b6a01ba1bc41eb34bf061dc187f0add01ee70add41d712720adbccd41ff6065881fac23d3770adcc2ba30ad842a3b37a0a401dd8aec187e0f90aec950b186c10650a888898196906700dc544045b02a2907ea41ba00adcc067267a4b87fb)))) (cond (Nat.blt j 22) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x106ec4006eb45917bc2d3a014f01b360a0a81c428fd3ed0b2c0293a07b8c2c3c0a0f4293c06e9e54f182c1424076a04f42a5c86010019ae066c41f35060941828060b41a26068b81a39061dc18fa06c81adc2af0069730062065fc28fc078b82be75b10a6a84061b8bb42e5d0e01077ac2e5d0a015320b4d02ba31e306acc7c81fa407dbccd92f81c2063c0b0ac2c2a01cf01874061f42bf20698c1822060aa0a594681068f018f6064881c73069a819aa066b41f310abb01a225ad0a6981afc0657c18780a1ac1824066cc1a2a512fc50a4dc40c28f6079ec7c469a5f5952810a1a02de306bd400ab9c63fb0019a413e36818292b012ec1a264fe0b2e82d2a6635c1abe3f63af6670a5ec2caa54dc53a042ca00b28c037151814765ed0b3ec00668029300a49c20ae881eeb0b6f13f41abb0a0dceb02ca7011d17ad3d96e028ae2430a5dc2ca61ec0b1f428366a307281507182c100187d3a900c954106a3150e8187c543a060a5506810b1dc2830f654109041c79000150c9c10b3efd95082411e23a101fb9fc5fd81860061a418e3063bc19ef067a81ff006f9828e30a0ad8dc63e74216380b281984d842c760a4910d178040dc532804dfc6d3d950c6413630018e0063b10c419ec06b9818f907d906f8d8950f186c1001be10a09818ea067c82e54ca01a7b952a041be5953c61b042cf306f8d39c1d360a3f02c6e0a5990b028392bf954c63b041cf2002e5d4e0107bcc2aae063f02ba307f905081fe50a2e029e80a3c55bd8d829683f6067001fe3060e419eb4e64a006a8c3b654e0107bd8dcc0365d4413b96210a4f8de41bf9076c828b80a7951e028bb07cac2d6a0a2d42d7c0a0a02a7206ad41fb70b68d79c0071bc182f060a01da60b1985f01f6000a84260429630b6901bbc0b1ecfc58c51f01a7f0b1acdc00063d82aa80746e26e13b337f17a7bb07a9a125d4a81142d7847a101efcb75c64b044bd0a5d46816330a2e02b7c076d41dac5a85fb1ab36c0025d4ca017b6060a018f107be9a0b0f01eb912c1380c2d7b0b3a401d50dc107be80067a93942d7b064981ffe07aec1d04d400609c182c07ffc193e065841ee5066d819b7066f819e9062a81ab0302aa0181975566569752b61b0428250a2ac2b720a2b1ea41d7ca82b61b05707bf81b693a93e2554a5d06810b5b82cef529731a054cc1f7907be01f2d07dcc2d334e046c0a0917ac007b802a7b062c4fd4021d49810b5d42a77060981ff9062a01ffb066e01ef312a1c198214c420107ccc4441a0192e6b252452300b97220428a50a2b9ca54c68107bdcefc2d6806d882ce90a2a9407ffd1ac1a7807b8cdcc0062b0fc02a730a2882b6d528079cc4ccee81d7300187f062acfbdff0182107fd01dec0a9c81aa506ae13c0879d7190e8106cbc1ffc4428a7077881df60818c1eec0a2842bbd52607cb04c4ee01d71001aa306ab53ad2f019a9066f12d8187d062a4fb418a17ee6ac4fd00b974205d2d8ca8174b932a041f750b0dc1b244b83b83a274b952a041e2e078b01e2d01fd5fe81fed061e0187c060d14dc30ad85de02d2c07be41b2907fd8063e061634078a41fc0060c81a7c06ca41aaf4e7065f01f264b57f37f8061d8187a062881feb5350759c28780acfea2dcc6810b3f02d290b4901aff06c98df41ff35eb0abec1d7d075a02d263af002a6a0ad842924a8b752a06a2e54a81514b8077c7ee061c41925065f41a776684f353207b33f985c64b041ee61718ac1581fed754c63b0520659c807dec1a3d437407081eb95fa065c81ecb0292dd4e813c9b41b74428751a043d8031d44c1328510a0419ae065b41d40069b81a7d7734b706bd4196c075013a58f81867065cc1a6d3060ed428531a0441e6318ca811419e5010b41a30070321013941863065bc1a6921d4f182c10d2848614c28106bac19e33696400a8d81b68752c61b0692dd4a8100183d4e67ba63433f0b4ac1dec4bf768065a41a6352f (cond (Nat.blt j 17) 0x10afc42bb2070fc1da30b4a1df01be162a0b692e3718e81531860b041ca96e0ca81a7b832a0418ab079943b69ca01079d42aae076c01c42c2f4f90b1980067ccb8dbe42e750acd819a10a3c02bb90b0ec1d336a5010f90fc1c3a06f951897e01e780a6a42c700a6a81f3e079e4306fd41aae0a2cc014c4041070c81bfd4ed07a89bc42cad07a8d7e1cb41be9011801e760a69d0f029a8079dcc0a6a41e7843d06f8d7d81f3c77e067bc8066c019a8079d01ea100fc935041c2806fc019ab4ef4b30709819f1070c81bec525079fc1e7c0b9c82e620a3e7fa5d0e410b38003b65d8107bc81efa0acc69d2ccac1009742304297c0a1ec1c680b39829a00a6981f3407bdc1efa07bec2dfe0a74108042ae8001c2b435079c41bbc5ef0b8ac19a26e90b2941f224bf079ed7c4187d77f0a5f81c2406f9403fadd010a2a9d7b24e810acb03f9d52014bf070b01ffc0a3c028f9010c81bb85eb07cc41ba80668d7a01e76079ddb94073606dfc197906ea419a5065f579c1a790837f04a2068a01c2307c99bd82e2007c9c297b621001b7e06eb579c1a7c06ec57a418a30629818ab063d418fa069fc19e31a50a291ba57b419bc063942c610a3801e82c230b8b429780a3ac1ec1c2a0b998006df41bac5e6069ec1bb05e80628818a5063d018f9065dc197b06df9cd01c24382e2c0a5dea1ed82c10aa9c28a311fd4a0a5e81f280b5b17f8308186d16016a7eb0709de842e64075f41f253ad001b7b06eb979818f2063ed6d01ba5065d41d7b070982e63075f01f243ac1b87a01b27ea00197422706de81bad5e50d8732805fc81977065fd6c868c01d50c4100a85460402150c4107bfc21720619c2d651b30b6c82caf0a2c03801bfa1bc4780b6ec2dba001b7506ea1780196f069a018bc421870b045e01e3b064a058c0065b4186a0ef0fd0639018bc0ed98480418e00a5bdf847fea365d681001bf706dc01ba35bb065a8197606de818757270a9e828b24a6067c418b70aa941ae859ce1fa5799784036e1cc100cb82706c87182c106b8d0283a4036a14c100ed8550509c2d2f06fbdb8828a507bcc0361c88107bc41df000db7260419f206ec15b74d53b052cc02e1d1810d87428042e10860107c940064f81b6406ddd6bc28a647a060d4196a0b4cc18ab7a107bd41a6a069c81b6e060e42d340759c2da52fb076e0696e1718ec107a869ee152810b1ec2c2f0a1f01be6c97f63b07257d8ec1060ed7c82be00a75318042bf64a90018b5062f81b3e06dc56a428a06ac06fa41938474060bc18ba0659028b60b4f01d3f0a2b50fc2af4a5b874a041f3d0b0ad2a068ccec2da25ff076a8a97253d8ec106f800062c818bb06cec1b6e5a60a1f5aa41be6064d51c4182c06289de01eec46f065855d01b65067a5bc834a50b70b4b01f3b1a10b6801da806efd0f42d7f0b4bc2d7707b8c2d2a07b881d3c06790db25d318ac117c079980062c018b906ce41b6c5a40a1eda9c1be4064cd1bc182a064fd5c81b630a1810e82d370b4a02d750c2d290b5e85e81dbf07b8510095425042d7b0b5f5abc2d7c06ef10e80064c41b3706da9688287946d060a0193d062b818b76a506f88283e4380b4d42d26061f9bb82a6157006d84183c5e80783c29720a5a81ebf281ebe076f419e05a1f654e810a5bcfc024a10b38c296d07bd82c6f01a841db12322800feba88043fae9e010feba58043fae92010feba3805b99c89b91bc9bc5bc1bbc1e3222f06cbc1a35064a418a6060d01a3d068d8192d062bc18ab060dd4a03cc2e4db41cfa074e88c16894d88c42cc287e0a0415a020afd02db00a0d41bb306ed90c428360a99429290a8e4006d855e559c1836064d01b386e50a4a81e3c5bf202da807afc706ed428350a4a0287067c06ee428a606f181eb607ad419b70097425041eb622a078e41da9171f6543090550f182c13e20dc5428040064bda81a841bad46142b074ec2cfd3270b2d51d00060d59cc6d8286a07acc006ce95c81965060bc1834061f0bd01877141bae57687c653a042bab0a1a03754c60b0428ff0b7b42872 0x400b3b53a81bec4b91f90e35fc06dcd3d92dd2f41bf606ed41cb906fc450b3ad5f96cc2ca00b8d41bf90b1d42602ce10a9ac2de03f7482cb90a5f02c627ad074e9c002cec06fc040b3a95f42c7f5e13b80aca41beb4b60acf57d01d254e94b8187e03b660a010e15fa06dc53d12ec1cb757d7290b3b41c2c3b9075902da60ba8738041bf977c017c41d2206fc58c7042c10b3a17f01b725224e506f9d2d03b660e011f34b75f606db41bf006ebc1beb067ad4bc2bfb0b7fc35ae5790b28c01d508c10b3a0edc006f912c53897e41b6f4ff52d0ba875806ebb662810afdd7ac1cfc0b38c7bc2e52cc1caf06f9d2ec2cb70a984306fd82c73073a42df90a2dc2bf51951d8428106d9800a5c002a10c8106ffc1bf40eba438042cb96ed3ee062d4006ef52a02a235fc06de8a4ba5ed06d9139d2a92b81be706e981be2063d8196c4b60b8ecc0b2a890b6c59f4193c101c720b2f82c6e4200b7d01df60afc02e660c2cbc3fc421009732504056d0b2942c6f06fac006ee92942a204b7065a4900a87420418640ea874807abf262810fea748042ea1d201675064d12982da90b6a97941b3c4bf5f406dcaa1370ac10b8c82ca14a15ef06d941bbe06df41bb9063b52b56802d290b6c81cfe0b4acfc50d02be7077b4fcd8902cb30a4f95995ec2c7e0b7f41be4073f028f2a7ed95a04006ef01b7b06edd5e95942e650b2d42d270b2cd5f81c67012ac1be906f9819676e90b2b01bf306fc41db642d0afc325d48641076dc0077e82e380af88021509813fc098a81bf076f57b076cc2bed0718c00bad918028a25bd06cd12dc1bad47a5e806cf81bb706dd81bb23ee072d019b2076c82ca10b2b82cac0a9c41c6253f3e7002a2f0b1d81a750a89c2cbb075ac1b6406ac42b7006dd41a7f061bd4f8193b066fdeacf80292e0a4d82eb573f1828ea142074981cfa200064e8292d3a753d063901a740c24f40af88d8c1b365bc00e9818e3069cc19ad0b7c0576006ce9384d881d3b071915f800b7802e32077d0fb8287e0b5f81cf0001aad3bc0a4c9cec0194c8c1064d829290bac02a2a069c02a220b2d81d660aab01b3806cfc2b6b06dc1e985061069e8186a063801e76073b41c2f070f13882a6957357473d0064323042dec0b6f420b8bc1e613eb0b5ec0064d019b8069b81c7f065bd0e90c000b9061d42e82ec2f02f42f9e8de841c6b06e0600a9897067e01c71071b8292e201933062f440dd8d4d81f7400a8722041e7177f741c2a736071c828e10aba95474470078d00067bc2af4070c019eb52f52b4f30c1a31067f41c2c06b8c1e334bd4ac0aaedd801e254eb0b485b842cf8077f42b67077e02d3e0018ba064c019ee0abcc2bb607fa41ab00c1c2f067a94b93c82d2900ed986041a2f070a82e2d078c52ec2ab907a881e230b3fc1df6077ec007f9c2bb4062e0192e067cc1c690a4a41c6c73e078d0e942e2c06389485cc2c122c06fe98b18f01bec078bc0067c41c670a49c1c6a77c0abbd1d91edff81bfe067d8196d528071b4297d2c1f6d0ba9325c84241070a81e760fea528047070982d374ab07f8c2c7a22907ac82e28078c216e5ca811a7062b519d1d44a5ec64a04297f190c24152b078f0000a7541041ea53bc07df94a42d6b0019ee07188307d942e7c0708c19e2070f54f81e6a06fd91cc40aea81fbd06a9088c2cfc0b88bf1884241078a518468407325344e406ad00067e818bb470070fc19e6070f028fc4f9071801abb081f6207980446343f0788c0067a81bf206ab0192c6ae06800874220419b943d07de1cbc1e7f07d801ea70b1bd4892801e3efc653090400818fd06fbd3b188428f8002cb662307094262006fc01bee06f8819a0062996f01da4002cb562106fd58881c2462006fcc1c38066e82abe466071841f650a3d819a84ea6ff7225bb062941c3b)) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x41c3a6b9070c1ba01c660727cad81cae0bb813062b418bc068a03903815e81cab064e01a731569020b9f82d7e0b9f570fb57c53444079b8c1c39072a15e56995d4ad41cad0bafc2f2c10036e15c1565075d01cb1071c1adc1c2e6e6071902a01d3c6730704418ba063b96c419ff0be66f4ec0bcc29ed50a81114ec2f2019bd01f7c001a6f201d72072941caf071b9b801c366b5070b1b901c620a6074e99c41b9b5a35722b2072a82ebc3c18b8063b15c02bf75760bca50456bc19fd0bc574063fc766d4ea0bcb83a950a0100a8654054e3abf6d681ea8fc6b054fc1f7787b542a04057d071fd5b05d82801d3466b0b7d01d6c072a41c686ba070c1abc1c266be070f01a152ac072902eb62418b2067f82e82d95b95c01ca1064b82e740b5d02e730e80f106152a001d6b071f81ca80719dae41c2f6ae07095af41c3b07f074cd9a819d457c56b2ab0728c2eb52018b10639419fd0b96ed66e1755a856d56f6a75770bcc42fa70b9f01de8666a74b62b054b02a374ba4fd0b9c43982d6a07ad9bb42a27095e1f0e85270b2c12f02d7c62f6640b59c2ee6072b41de50a6ec3ac006507d074c59a15d41d69071f01ca607195adc1c2d6ac0708daec1c39495e95a4aa41ca10bacc6067ec1de64b907ad5bb02a265a61730b76eb0be942a360b5a55b42f2f6640b9c13f018af52b0b9e818a06a52802e1d08156e0feb7480403fae9015230b2b12e02d7862b6600b58c9c02ee2b7ed95a041de0015882be95680bbec036a15c1a54dc3b055895cd1570102f28076fd8f6e9370ac10e00eb8748042c95986b0057c5690b5e15c05a42de70640e54ec103ae94a0106f0b00b2e82ea14a010b8b005795660b5d55dc1b02cb80bbe14c2ea3716c10b2bc3aea1e01baed95a040071ad4d940aef41b01d206376a006fd96995a54e09e05894e94f1a981bfc074e01c70564401e790bac42c680a8ac1eb45b40b9a41f3b0a90a2cc02a1d4810ba8c3aa1d6010b6f82a02dbd00da8470690b706c10eba42804910193d17e00dba87054e15803ae1d601018bd2f02c620b8e13e57d829ed4a9076b0fdc2eae3f34be5b7a5b842a04fd02caaa8ed94a042c630bafc2c61b84dc3b07abf6e281014dc2cfbbadc64a042e32064d02c3c4b6001c3c527142bae53a529077741cf16286ab06ef99c41be757726907313366c06f8d5994b41d2907285ae00210c8410b4c030b4d82de73f83f0071dc18a20b7a55fc2ea10a016fa001aff070e549020aead9b81be457453752607407013052a074982df5076cc2d60071071d5fbc0641ced62406ee81c385235350a9f8275ad1e001c375225340a9f170a9f41924601cec62366c06f895c94d54901c81b84b999c1bbe56152867206fa01c61070801d24070ec1c3c530079956b01d3c0bd805066d8187e061a81f6c076c53982f2e074b42f67074e29d2d8ec1ea7fc6b043a9d0a01014c02a790a9dc192052a6a1ea58a8187a964a042d3785a964a050aa5868182a961a042f610bcf829ee060a1caa5868174a963a0552a58e810e50ba74280402e9d1010ba42080440b1c464b600ba75605d6e9d28102eb7196810adac2e950a010ba754804ba00070941c260a6e43060d13e00070813ac1c24070942d21553f42a650c29b00a6e212a58e81060c93d8006ff93a534fb0a9902cff4fc4eb0f562e06e954a01c2806f9c1c254f8070c831001d0c8c12804fa06ff13a43cd8b01ba35264e74ed073a41d6a070f8182f0b4893cc006fed3993e02a61063a18c01ba65364f94e85920f262b06e894953b01ce8075d4182e4f2ba7dc6b061ea596810a96438042e9d0e010a6b01c3375a964a069f7192810b4ac0063852fc1df7070a99c01c2c070a41c30066a01b7606de216a5d28106fa0182a0085436041b6bcba76190429a20b3dd4ea58a810fba738041c310b3d81e2dbafc65a05c902e950e01 0x123d06fbc6e81ff5001ba607f942f670bef460adf02978002895e18981a26063b81f819bc62d07322633c07f800069ac80a162c50907222516533b781a7907ade1659528100975470435280bd8c79c6982f640999d3901cb773d001f736741a60bdc400087547041b7606de9ad99e81cfa06ee01db3072e81c6a6f26f466400c4303042de16eb0b3b19c52a95e02fb657c0aeac2df2015e15bc1db301890c33313d1fd06a0791640b3d82f45941bb30c1bb2060581aa5067f420bcf55c59dc00781632d88c5902f03ae9d6017819fb0b3d01bb106ec1417e3310685fd0054326042f210c1af50bbe14c42824076e00190c8416ee07dac2d2157b002eff5ff1c1942f3a0a5a41a6632e0b6f836ae67206ec01dab072c98f18fc2fb3874c31b0428220b4e15b82a6b56f0acbc05fd1418c2f380b6f02cef06eb01bab0a59ccb04d81c81b754fb07ed1ac81c55b42aa90c01d8c5814b252b062d01db64b601ac029655fb32a07007ec95ad4881b7306f0aa9c1842f360b6e81b710b3b4031d4c4106ddc2dfb06c844dc1dbd07995da01db1076d02b274f1001b97d01c6f06fe01b6406b8019a45e806ff81b71564062e94bc19a85f21790aa9419f21b5062c5d9c5d81bbb06aec60b3ac29630b7e828320be902ef9101f645740bff82ef06ae561127077cff190c641a5b642a041fe4574001ad5857bc19ef06db82f2f1e9068cdaac1a2b0bbb57cc3820224fc6310904ce01e6400197f0699c1a41bf306fe54a82aa0062a41ba0069905c02f2e06aec18ac17106cfd4fc19a3062d45d06c17b4193d069d438295e3071a81d64068fd8fdcf9aa0dfc1fb20bcf001d484010a8cc5b42c3c008742007f194864107ec292d94a81078f00061069a4021951810a0dc2ab006bb018d7b941e7481a2d0ba8548042d2200a8542042f7707ce43aa1520112c0bdac3ae952010b6e45982f244eb0c287b060ad51884281072d1acc2f7e0b4d02ea60b6d41ca50adb818aa017a04a4484784e744c82ebe1c4069a425350b6d18f02de90a08405e7342ebd701a62068f020b7a15b42820072d98ec05e61270ff1bf31b1301420699d4cc46390aeb14bc00ee7a70a76328041b3f0178c4904b43ae9d201202eb80fb1bb5d4bd8d42d2507e898dc18a30a9980258c90113b0eb9548072614c241fc95309044d44a80063b42c315bd0fa0f61b60c193b0b3d02e7b082e6d0b7982f3d0b6cdff82de50b6b02ba3069dc2eb40bacc4a16d81a3e077fc2aa70adc01def0018ec0b0c02e7a0b3cd6f06d403b66101064e501c406ccc0258c881525061ed9bd1fd6cc1baf0acfc1fb20bac42b3b068ec2d2808e0a9980061b81deb001aa4063a02c2c0b9d82cef5b80f11b106cad8ac1cab071ada902f230b088187707fa82a594a01201faf0bf8818f6566fea9639055b40063942c290b9cc1a2f54a0076431042dab0b5e401d8c9017f40b1e7f1950e410818730bd898941c65016c43a82ea1ca0107ea159d20045af12c00c6434041a770738d99001d8c8810a8e41865069d17d97a818bd0e606a881cec5b90b6a81e63016b01cb3072e01d7b6e96be6ed072b81c77070fc1c35071ad5ed6e0aec2bc1d6367a070c01dc1902ee56018f50dca80150c9410b6893c80075e41cac072d81c756e7070f5af01c336eb071a42b41d616780750625aa5792b9072c42ee35818f3068ac68d6d95f4f0b88420bcd53c42ea10b6842ea00fe016a41cab5781a20ac075819dce0b8815d81d02bfd0c2e390ea8428041d77072d01c736e5070edae81c316e90719c180adc1caf0bb854062f41a295b4068883943855ec8076aca0169c1ca95761a00aa074f99d4c0b7f81d76072cc1c726e4) (cond (Nat.blt j 21) 0x41b2806a8019f05294fe076f41be906f882a624f40b7f13e00066d82282bee6a61e73b527f0ec382ef1076c81d71077b438b10be981ead58fb02f4186852806c9c0342ef0076c41d7000a9624042fa30a9620805a8c7909f03a419b3078b01d2f6af0065200041d2b06ddc1a797b17b26eb078d419661ad45cf03ae8ca010b7a41820badc63a041b210c38aba84b92b054ac2be667e00667a065d429790a5941fb667e2770e4066b82ef5065d02ef40ab902f330ab8c2ffe0e2c02f2e0e1dc2cf20050bba01da9075a060b6dd9e028b406f942b38066b4192c06bdc2a5942010ba902a594e010fb0b88aea371ac10bce16cc19e30b3b82be00ba9c2be15b107ec828bb17c102ae60e2946945b45b02de2062d41ef80aad02ab70acb01dbe07bfc00ee7de5530aefc2ea60af801c6606ec81b2c50e5e4074d41bea7287246ec070a81bf6074b01cbc6b66a57b173e202ea10e385a962a0612a58a81102db10e2894aa586810b380382a0bccc28750a2983d45d85d41af7066ac1e796350f7b5dc64a040243a56fdb9c1cb77390bbd9bfc1bf16a00be00a96540593c2ce717d72207091ac02a590a015c5941dfe07888d66d582ef30bbf038340a498296a07fb152a58a810a4be57718a814700b0da97718a81954c32b042e9486010619019a206f9c28a40a2996982aac07e9401c3852202bb30b9e42bb20a2842ce0441bb3667665066841be60a28c1f6c0a2883078d028ac733077f1bedbddafc1bfd06fa41df8072bc1b756780a2a01d3a0a2ac2b250e1b82eed0a48029280a2942bac974d32b042ef573107e8c2bb50aebc2aaa0b4c829260a58c18720a4a41e700e0b41fef002fd0182cbe663065fc1be40e1b82bb16650a2802bb007da41b3b141afd0b9dc1ba3070dc43c1bb107b981eba0adb01c2f0c1dfa07499bd5af42b3706f9c1df6073f41b736760e1d81e270b398387f0e1b42ba50e2865cb4c6c17a37a207e8438620aeac00bd3840b2f01b390aebc1afb00eda8404c082bad070d02e7406e801ee307adc2b69070b1988287d07d9838320a1f819280e1b0387c0aeec2ba20e1882b2f0e1801e3f0aef018a20aef428b1002ecc082bad0aeb0287b0b2e99859881c6506ec419f1071ad6c4192757c63f0a584197b0e0c41f650a1f01bab0a2981cfe0e1ec2bba00a0ba6640bc8c2d7c06ac8706ef56c0192656d6f90b963e0a4dc2af106b9801d484810c1b2b06adc19ef633063f1abc18f906fc3f194c6410731f71e00beac1ab307c8c1d028330b206f07abc18a40e1b42f3a019842dc40648c283a066841bb60086322041ca90b25ac1876610a723a17a542be607af42ae507ac428ed0e1b01cc1cedfea96590419360bcdd7dc2dff00463e0b5d82efd06a802d0563f06ea9bb9ba9ac82948e12a81bf006ef01deb07288283166b7240710d8e01a38066a0197407fc878018fe0ea8718042ee7064b438200029c2ebf0bb982fff002c420c2ba463b0019ea065ad6981ba6001a79582bc1bb03c1e260ab9818ef078ac2f74141b380bf94206ec818fb3828730a4b01daa0b8ecf95bb8282a00406f07e982fe406e06d06cdc1a78541baf381e250ab9418ee639077a41ba46ac140194c0c1065a08c528c5e41c7b0a3801bc2ebb1b9984c32b0419a07f9001ba52c1e20636101de606e85b95aa4d941be7077882ced6737ba0a18026a10a1882eae0a4a02eb7063d806a807785ee41db5071e18d41ba04a036406594a0aa1750a5fc3b83bc5d8f9540bf901c66170cac1068b46d80201a723c1ba9077fc2abf063a01e240bdb41e2a0a862e06eac1ba757e063d15218ca8162b0a30a4901a2b0e0ec1dbf181da206be58841db2076b42923063a9e0a0b81e27141c3f069f41a6f069b5486182c10b8c81a661b70ea5218046f18b7abe616811b9 0x42e6c0658028361870b1b02d780b1a82c6b0a4ec2bbd00ba8750438fc0a59029a62250a4e42abdb4dc63a042bb40e4b41d3506dfc2e230acfc02dd088100eb745041a61001a236ea063841af401bf42981c6e682f690a0b82e660beb8387e4decc9a01ac1d74076881b71078a81de90bcd69f718e813c86f607e062fc78c19e10bc942e90ca010ba3208042f24a4dc63a0481f90eda428042deb1ed061d82ff90ba5328042a297718e814f701bc5207e0bd8428260b8f82fa60e1d818c1d6c061a212e5ce8106e81bc819310a09d5f41c30077c818650bea9bd01b7606bb82830219c18e81f610a1801ff0081ba6182f6c0bdac0075a81d7806ba420bbd418fc0aaa040019ea6e2075a5c94183dfc65109041fe401ad02aa737c063880075981d7406d8c1e01c606ec06e841b2b062c02ebf0bd9c38290b9dc2ae707fdc2fae0e1ec2aa437166e1006ee077070fcb0bce81fff0b8dc2f7f0e1bc47a40bf99c075941d7306d89bac2b7b0bc8c2f6376f06690386b0bf941ba006ca818b10b9d8183f0688418af06dc01ae807fd82fad6ec2fda4b872a04283907ce838270b7bc2f650e1e41ba60ab942aa236f66cc97f65b0400740be8480bcdc1ffc0b8d0192807ff99075881e3c0087432042eb06330097430041ba77300e1fc7e01c280bd8610e586c1062ac2f3f6af068c819ed067ee0c6582c10eda718049fe9ee0c681012074ec1d696b406ce01bac06d0618c40db902fa30b7f02ebc0b9b1cc01926065ebf19506410adc019bd01006cd81b3d0858c1a819e7074e41d6706184183706b0bcb81def069b81dac072f01baa065c9af82d370b0a42ef0482d3307f881fe30abf438f80aff81835063f81d730aee41ba50e2e800c2c2a00dba830419e5001aff6bc341d3607590183e07d9c1ba706eac1baf074fdabc1b330686bb6bf0b4f82eb706484182c078902ebd0a95438047101bfa0a9e819b70c2f3028907ed42066071941ab8060d81ffb5f3001d34075881ba50bdb15f400b8941df87230c187d0019019ee2746b8241d3207580183a07d8c1b2f06e8c1e2c070b01bfa060b8182d0ada02faf73c065d01971061f8187c077dc2e6306ad41a250678325fd92c1c95f64b049d09d41aff070f98dc9d82b7a0a8fc2d230a8902afa76e00606cb01d2f074f418376b80bac018fa077f42eb60610b4dc182d07881aa01ba008182b0ad942f2d739065c42c3e061ec2e21060a41a22063d038350bdb02eed00182406e8c1ba7074f0181acc1bfa0a9cc2e2d066c02e77fc64109042dff07ac41fad0a86438042fa974182706abc19675ea538642a041c3b0bd8d5d0071abdac1ad019e40fa2ad3e31f1241aad067f47101dea081af30aff18a1acc2d3252b06fd81bef0a9bd4841ff00b8a54941d380609418325220be9c1f3b5232716310b8ec38215ed0e088d842f2e060c42fee01accab03077a41dfa1f00f90678db06589ab81f7807eb81df707c9018346f507ee81de507ed9acaa1ee4ec10afe02ebf07ec428f307ec81da60a5e42fbe07fa838e70abe438aa0b7e81831063b41d3e07ca00181b32067e81aaa6b12aa0f70678590bbf019606ac07f85ce42df9063b41fe30c28e80ada820b4942bf70baf82bf80e2a828f207ec46cc28e70a5e01eb80ad8c1fe90e2f02aee0180bbec1fe00b7e1abc2f6e0bd802e370e0c02f650b9fc2f266bc53c074e5efc06af3be2a80f5066fd70afdd4c400c1aa76ae1ef3bd2a70f4066f96294482e350afd82d2c1c2f240bd8c02a10c011f2154bc06ac1ed1e9502ef7076e01d77072b8d4c186e3002a189010768002a0c801011066e42bf10b49daa1aa4798ee03bda901aa2067c94801beb06f902a644f607f942dfe5e24fa336074b4196d060993e02fe36260bc8c2ff60bfdc00d0066e04302bf00b499a9daa0794edca843b9a8c2effc984219041869))) (cond (Nat.blt j 26) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x13ba5b906dfc29f901906210a0630e33ae07ec81fb8065cc1e25931c60b042d280b8d029f50b4982d24a8b931a0439aa0b0c01fad3b7060b80681c30019070d00601c340180728405c1ca4016072980581d20015074800501d26013074b004c1daf012076c00441db3010076d00401e2100f0788c0381e2600d078a80301e2f00c07bd802c1ef800a07bf40241f2100807c900201b2f00706fd00181c650050739c0101d7a003077c40081eea01de849c1cef068b82fea4c1935064d81f2807ca8d20206ad01aa307c842ce70b3942fac064d029b60a7803970064c41a6a069b02a67064901ae207cd8186f061c02bef0b38c39770b0e01f700afc01f740b1842bee0bda42bbe00c1260bfa52064d41f29064d01f27073b9ddc490aa42f2507dbc1f7327d0a70a8082ce657e2712760b18002c196c06db8a984941ced776442fe8064cc1f2612307db862a70afb9d6a58e8127d064cc1f272a707dc49b839ae2730ba7418041b81f6907dc9ddc1ee306aadd98192507bac1930064b42a7606f076fce95de3f24c4241070c81bbf06ebc3872754931b0567350061200bf8cc064bc1f23064b81f21073a01af60b7b1f0640ade036a1ce010da8718041e019b706f85f842e30068ac1a2e0630bdfc1f6707dac1af20e2f819438af0660da854806a1718ec10070fb7720b7c422ad241cb307cf800fa0b7c1dc42fbd18192a07cb01d02072c9fc818e3064d17801bf306dac1abb32700576c0aff43aa1ce0107cf41925072ac3ae5ce0107bc81eef06ca81eed07b92ebb262812ba2ed003d42fb8079e41e38072f5db41a8776c0b7aca9cab42ea0c2010ba8328041cab0befc1bb67ff062f039210bc841f25077841839853962b046c01f210ba8538040214c0815e80e0981fb0001901a7c06bf01b382700ef0e8760072ddd8de069ddcc81eb3076f41c2e06ee8029d80c1068a89c42f6e0bab82f6f22c265441ac1b4b2380e5e08f48fc576306fc41b7b84ba32a0616e9d2810e5bc2c262380b9948f03690820106fec98cf914ac1ddb840641a7206ed5f069ddcec726c070a48d03a81cb2541eb226d0baa88a0d06721cb41b3706df41bf306bdc1b33076d14076e02fad079b81e2d73e00b87440550b875380402e1d5012018b1062f0984f0da84280616a5ce810bed05c4383d0bed804c1a6c07ab19069c5cd43901c232670ba90888706143a960a05c981b3006fb01db10be981e67078981ab90da8748047060901ab60e3bee37192810bec02e10c201221a84c63b0400be4c1a6b72f341a6606ff49842e7e06ea42f3e0bcfc2dc1dac067e9c72106cac1b7107a981b3d0be841e62078841ca6079c41e7a07807d072e82abb1c36a1d60100ba872042ee806ac036a14a01b8dc65a04a0b85328040069801da66fb341a6572906fdc8ec1e6b72c06b941b2107688029d84c1062b41fb6075071a818a106dd01ba20bcdc1e7306b988e02dc2f7a078ec1dfa071fe1ea58e811ff2380b873280439620af91ca888c8e81b6285ba72a04369d4a010b9942beb007068fdc8c2c82f75078d81df5071e82c720b5f82c7185a963a042c87e88ac2cc2e630e4f83934142060f01838101db6076c82bbc76673523c2340bcc428690b9c41e6d0bcc8293922823f001a3d06af41af92317210b0076b02cc7f818a60a49cb908d12308d82e9cca010b9bc19fe232076cc1db90ad0629c2eae40898007b8018390baf41db3231763001a3a06ae81af622e6fe0ad0bdc01c750a0d42bb7073a82e6d1f81f71eb0af9c3937287f47f0c5251fe34f067ec7e41db107afc2f2d0ab0ba942f2e3889000ac0bdbc1e30066cdbfc1c41d7a06abc1ded073f418028347ac 0x10b6fc1a02afa074a02b2e4000ef0ee0b80f20e90bc07506ea818b41828660a68c70649418ed0688da072a8306b06e9819f40b4ccd901c204c39bf06a8188c2aff0ada440e2a42079901cb6068e42b627795c283f6418bd003c42ec3a02dc3b43b99072a450a1942d3236306ffc1a2207406ea418ec181924062cc29a285a932a041a510e6f41a7e6210abf42b6775a932a0438a6070bcdf819f10ad85ed82a34ba7c64b052dd30ab54283b062e400e60e90b3081a2107006e941c2d0ad9d8f42f60072c400e70e30e90af0ec0e806f06e9018e70a18819fd07abc2b1406fa4c065061e818ae186b44375875a94b041bf90e6c8c0a0fc2f200699c2c7495c643a041a2276a00380306c06e841c296240b2e42cff06885d52582c1003802c43882a8f071fc1ca7067ec1a81b7f0709c2b610a0f0397f082cb70abdc28370e9e18f83a77073f800e10bd0a90e30e60a0ec1a41b7e06384283c067dc1ea90a6381be319f061d0dbc1bf41c2efb069893c21ea552810609c3a7611d2a4ca8174a953a042afe4ab0aba800bb0a50b90bd0e20bf06506de818bd0a0e019f307a94288a06efe1ea4c68168da81bef00eda86042ef5068f019f400a875306e9f196c1137061b019e0073cc3874a7c653a04282d73d4a50a8b02e9c8601a7c632a069f70ca810a09c18a5002c42d42d82c01fc2d028c2ddc5d306dc41867067ac3b860b8d82e356c28290a0b42826739201823070b518c1c730798839e5142ca90628ee1f196c10e5fc1bb30e5c01a3026b0b8521806a1718ac1002b42b81fc2c82c584cf5c2822067a41b6d06fd42b2f11ffd0f81c7906f8c19e70ea0b8c4282900cba80041b680639c2e0dccb5ea0b3d449ee17192c1067f01c67002c82a82b82b42bc2ad540c501fff061f419e40e70b8b828260b8bc28222819e606da81bf20acb018af06d9819b40b5e42ea5a85c64b04032a154100ca87506a1f196c10b3bc2c7ea54c63b069d718ec162ba5dc32a0425fd0a8dd4856e81a281be0029c1d18802ff3067c4ca803070c1b3c2802c60ba821804306ca02a7500eca82047001f419b7202e81b251eaea8f63b041ff1001f01e828028c19b7181b3b06f8c2afd0ba841df8077b41df50628a5cf182c1218730a0400a007d066882e7fa8c632a04186a07fb0007707407306306006607f066a419b20ff3ea07fb90071f81bf606d9987439372c19e93ec0e7d82d6100ba873042e7100da873042c6c06ef8fb0206f90facf9c1c3806f881c32001cc1d01c01c87066bcd541bf3066b403aa15010ea8328042af50ea852806a0ed82c10b9d54860c2c106ac0798007506e7419a91c1c755019770e6fc2e7407f881860001ac1c5a06d7819a81873819a50b1fc187306aac1c2e07fa0392c0e4ec183e070e82b3d5a30e68829aa07f8721fd8ec10c18612616e4ca81070a000676c1a9707206e066942c7c06aa01fe50c4061c01c2b0e4a43938060ecaa81b3906fa41c710f2065f0ef0cf0a3fdb87c63b04006c06ee419b00b1e8186e001901941ad806f073a41ceb0ef3ba07ef81979065fc1c6e06f981b362039272230bfa8293a0e5e15e14ec2a75071f838700b1c41fbbc85f63b0423b8141bb500183a00fcb850612e4ca81071d807c1a83a8ed41fb9065d0ed0cd3abf2e2813ee0019c181d341a01901c67181b2f06efc3a0ecc1fb7065c8197b065a419e1142c720bbf41866069f81c33060c41fbb0e4b91c4206bd019a63b24283320a6f80750081db80aad82ab706a981aa707eccfc000620603de065e42c70061901c7506dac2abf06188fb83e01fb297c632a042c675603f9061e038ba0b5902aed0e19801419018020e43af07ecc19ae0b4982c33) (cond (Nat.blt j 25) 0x42e038600abce50f186c10a8de1ea50e810e9b8307cb02b233a97710e810a0f819390068c6881a290b4d81fc516376b08731080429f773f0aff001a00ac1a107d9018403254d4106dac2c6706107ff02cef2070c1d3a101b650b99c78d50b6c838390a7d54aa50681767005e81963641bef07d8c016f00985370403261541069ac1abc1b0005801ca8064c10902834005d41f200abde97190e81064b82832005d0b0c1cf1501c002950cc1004e45d859c5d45d05c45c05842805a4934dd01ce5074d41d3907195706ef02ca3074dc1c6ca75c61b0419fa06dadc9002e9d50100dba71041ca8101c260b1c02b285e5071801caa42e42a4ea069896901a6e0b2900254c881077c01af306cf82e3700ed954042ca90b2943afa0b28c016e4419f5072b41aec061b1d5324ec1005b05841e05074c4f067ccd381fe90b2f1bf41d6f075b41cad06cc1aa0186a0671b085a972a041a680b1f81de31bb0e0941ae906bb294b186c13ea075d40294c8010b1f46943af4005a04f41d01d2d2c19ef6f9241d210c1d6b075a41ca96a4063069942c7b00ba540041ae5076f47c01b3106e06c06b005985904e81c81d252419ed06cf83077901d210a0981cbb00c9835047d41b785f7060902931005905984bc4dc1c07067ac1d316310e7f45c02b752f906ca802e95101081c7c4200c1a340e3d038f2001d27070c5030016116306d13462e0749819e800c973504025cc88107ef02caf6f03253fc3f84b867a068c0013c13e12712916006a0748c1c2f074ac1f22077c019e3181df506ce8193a067a01d61072e41be6632441cfd292c8029d518100a843604029d0c81065c02077f41b66201b68071d0b071f98a0fd12d19f0012313a12513806608193606f88d072d58b81d3d06cd819e4073fc19386f86ad1039f307b9c1cf5064e97cc1883060dc012212c139124137065073f91074e81cb262d304064dc1a2b6f76ac0c39f207b981cf4064e57c818402950901060d4012c0631370e9882fec0b1ac183a0a48c2ca7060e40136121134137138062381bba242dfe0748c02a1d401073d01bea072b81d360b3a41ef90779c19ba073e81c26077dc025cc9811188439ed182b655ab0d9754804361d5201071ac1c753eb4ab199cc2c3c06cb59b42af30e38c013312f744941daf073b16fc1ca6071a81c2054d973a0418321e00a3f178800fa12d1246c4c01e37068b039e9076bc39e85fd0e8e81d600b18c3aba0a3ec2ca16e20b0e41b2a004a84c04b84bc4b04ac3eda1230f706ec81be3074bc1cf3073bc2c2d0ab956882fe8071ac1bfd064b01c673e74a70098321055815a15b403f25d41076b01aac06abd50dd86c10b7c42df20abb15f82d6506c995a82c71fc731090400fe0f41270fc1290f3544a81eed073b81cf606ec41c686650609c1a2647c5a00adf01aa70a2a46c802950c41ba4c63b0460b0ec2ca13a737f07c54a973a041c3507ab819f86e40b93e6118854a63b042fbf0a5cd4aa4c6810a3cc3940121072f02deb63a06ae1794db000f73848848c4801c6163e067fc1aa01ab0739c1cef0eab439a284a932a04e074c002ea100100ba542042e950201074a41d74069fc5b84ac50b521080402d4c90106bf419a60af0addcef0ac01f18cd521cc281003e83e01c39072fc1ce70d9e81afd066902b42b753ba32d6b8631528731a0400eb0618c5e81c6d32b072cc39e50020f207d800083982f3c003d83b43803cc3bc38419f8068a81a2707906eb81baa070d818f10adc018f3781cae072d8b1439ae4680c1cba6680aa882b6856c6250a1d41a732290adfc2b2954a932a042aad0a18818e047e06b060fd9d000eb0be0f1241927701cac072d030e6b02b2407706eb018ef06ea01a25753960b04383c06a 0x1007e87f07f47cc4a87f82a4d078841d3f73a06becdf83a7e0778c300c9745043abf077f96b81d5f8c2c70066b0187e067e41e2607e076004a07c47e87bc7f07f429cb077fc1d3d73806be4df03a7c077841de90a88c297c06be82d760b8f82ae72a10e4bee971d2c14ab076d002ea1401076bc1bad0b843280498c64b9462a87c61b05cbc39ef6ba078a5ed81d6d0b1cc19630b4882ee006ff81bf62a022e42a971a04ca1c4281971c60b0401e91201f51f407f0e49c3279077dc1d3573006bc4dd03a74077d49d81d611a706cd82cfe069c01bfa42a871a049ec01e71f31f21e31f41e5076fc1f42e29076dc1ce3066302abd0a2e41af006ad81f3107c902d6c00dba41041e440c1abd0b6a1edc2ce50e9a02d6d0d97438043a77074f42eb6074a59f41e7c06dcc1ab30e5b59f839fe007803ec2241e82aba0a2d9dd818eb063b03106006fc3e87b880790aae428b5775063a818eb0620729c1ca3074bc1b6c0aded9d001ea07de81da85c19b3007847b07a07a41dc60aadc28b306ba81f2b0b5981801db1072f41db90b88d886ea3196c10ae898066c1a006ec7a87b079c3d86fde075102ab50a2c41ae807ca42d64076bc1ce2076dc2e213c2b9dc4029d09810eb942d3972606394187c0a5431804396576b63d0e5e41f330b2e03b2c4dc903aa206b9401b41e71e41e90f31bc6c1dac072e01db40720b7f97f0e766072803a67181ffb07eac2a050a1982d370cf070cc1ac01d0c4014c19ab07685c882aa20adf5c8c1ae30e58d10ea8001b61e21e51e71b81ab1ba1e6119301c7e267079c41aa8241ba4076a81cb6076c81c02dfc5fa076a01ab17ab573063808072d01d28073f99cd8e52891f81ab6082dfe0b89c192106b8c2cb907c9001e41e60f0076a42941ff800973120428620b4cddd02eab6fe06ea439746fc006bc6cc6fc6d47806dc6a07903b87896241c7b264079b81aa57610e9881ba10769c1cb3076bc1b42df95f7076941cba1c1e72069a41a65201aae7a80e8ed5c018bd0b4c85072c419e0074941cfb07a919c18d91ec307c841b7a06b802b610b89296e4ca810b7e81bbc722069ac01ad1be1b11bd1b31e11e20ec1e00699d4076941e700698c67a6062ec1caf073e418251c1c79079b01aa366e63400d9834041ab0478066f41ea1072c01dac06a0b7d97d01da206aad5b4036e1c4107485cf43a3e0e8dc2d2e0b5d4982952d86c106df01cb5a75c64b042d360b2c42cb00b4e01fe9063e0396d0ba882b2e6f76fd0699801a81bb1b01b90e71ae1b83dce83a3bba5c64b041c73075fc1cab0769c1942df15ef07fa001d085417750e9ec66f50ad9881c1ab6065f82c2c00a5324042b6f062d439350e9c82b250c3aa5528741a041d72065f401b317d1a91b707d8d8ac2aa00abd0294c42010b4e82d3b065ac9ec3aa106bd43aa3006946d83806d01e60069dc1c6d072a83af8073b5989bc98a0386e46d5f20b2901f3e625005e46c06986cc6c46d06d42fc5075e02b600a974180419770b0942a6e0ada41aa47700c2dbe0e8a419b2075b42776775006c46bc1d76075f82f202750e9b001ae1ad1791760bc1b01b1065d42a6c76e0b08e96d90e812310beac2fa40eca03b643c3b610874318042cfe0b4cc28690aca819640acb4c006b02e46886ac6b46a81d72075e81d3e074a01d26073b819a9065c2e9318ac100dba43041b3c06cd5b9c29770e9b41aa80b494182c2340a4ac2bfe771301e3d068c0346b1002a0c8c106ff01e3e6b9006981cf606bac3a20065bc01a81a51a9068bc2d3c0acd41d6d075d51a06f820c1c3c0bc95adc3b3a0e9c828630b288193e005b81cb63cfe43b39002c869869c68c1a2d0b4e82e6e)) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x419f90b5e02f75077ec2ffb2e400aa4a80ab06e4ab89c42b4ab42ac1801fad0a5805900295080106dfc1fb0954c62b05507ab01eae068e81ae80eca81b2d34406c9420b8ac31e814293b3b10e7e81dba0bb9c2883c3606dc500f0f42ebd1c3c3c5ea07b8c4ac9061a42afd0b4980501eab06e06f0bb992006d4aa89f02a4aa429c1b7c0b95308041fac3680b8a07961ea54e81183c324f00e0e4c84a953a041fbd951c60b041b6b5e40f0dc2eb70b7ac495d0e586c107af25d7186c1061842af50b3f802752a227e0a20a4d41b7507e982ff60bb881ba12e54a8107ac02f6807ab07d419ec0b8752804cd01bea009f49fc6ac98c2867078b81e2006a8402e5494106bf0036e94c1063f81ce342a951a040290c8410f0982a220670839ea0c292b0bd8819fd009d89e81eab76b6fb0a4a97cc19fe009e49e08f41b26984c62b0439e706ee829282ae067e42fe5009908e81d09dc9a09d49e468c1dc8f89a89988ec9e0a0ed072d1ff8197907c841df0075801d2c073ec3bac0f0881b3a06e0eda408051f02db00619692d94e810acc03a2c07a902f3c00a840204197106d9840f0a4c9ca0b7929cad86c106ef42a6007aac1bbf00a8726041d24069d01ead0b9f82f6e0e88dfc02f750bdc198c3af0001c49909c05f49c49bc9c82eb106d841ab00edb41ea20e8946070e01bed06be02fe5849320a042a3d069c81cb20ebb82920a7dc53a0419f0009808fc1ac8ec1b89b09848f45e89b81b361c1e6f0779c1d370748c1cf2a53b61b04bd5fd0196f0ee883bf80ebb51cc2da77ec0e3803a240bcd1fb41c2f06bc05069bc2a3a0c386906cf439ee0eda41ab600a7524043b3706fa02fe0001a08f01ac8e85dc9ac98c9b1fc83aeb0e2f83ba006ad4196d0f080bf82dbb06ed41bb7073f439ec0bd9c3ae106de401d4800106f9c2fed005d41cab6ad0eff8023a23226306806722f23322c23717426623b241f7406cc01cf0067d483ca06ce87ec1d7d076e5d0eccc3b3547b141d77066cc1f66075ec1d7f4f32e04bb076f4af8ae01e7926d0b8e53c81d662af2b506ac81d640edf41be10e8fd2c4ac8306cf02923009543604cb802310baa01b92fae3695281008b88fc8d89881909808dc5c08cc1b2c073b04141f70067c4b181b36643b2f1f706980bb037bb00c9755042e343819f5079c88079d06dc3a3a5310ede01aad005b08b08f41889808d09888c45b88d41cea06af1906ca0ba81b2aba5c63b0402994c0107db019ed1c025d4dc106cc540eca87c81a3b069dc1e64079dc1ba7079e82e9d4a013040e0c94b0036a114106a9c02a108810edc43a330089859c8ec8b81a6f00a9532041ba60bc84dd05c43b22141eb406edc3ab00bcfe1d2a4ac187a932a043b6d06afc3b64070901c3000eda54042d6d008d85888dc2e02faa66084a952a042a750ef807d90aa4c681008988c44fc8cc8d07f93281af90b890021d49010e8752805d4e586c11a60ef961fb6928107e801e65073d83be172a931a048743a91b042efd06ffc1ab41ee16b062ec2f220e5dddd82efa008a87ecc22b22c1fa1381ff1bf072d01a2806a981a750b9b25d718ac14eb0e3941e6306dcc1b770a7c4a947074e83b690e010bbc8d901af000a9430044ec3ae406ac01bf006fe403250d4100eda74043b2d06ed615298ac10eee03aa606ff038a70b7b001f01f427832e279301b6f076e801088019b50031e6066dc0081deb007fc8807a01dee077990078901e22182c745b20794e1081d30065b12b11ccb9c3bb30a2f001fc1fe1ff2201f512c1fd082acf0788c1d6173c06bf4e803aa0077945101e270bec81ded078856c41e13803ae27e60b1cc19af062842bad067f01e292a80a10c1ec1c72072d1cbc01f412b1ff381e2207581cec1afc0aeb01e202a806806df418fc6a5 0x1008e4c884acbc4cb4ca42af90602c2070ac29f10a1b02b34073b82ea7063d03ba4071e4032a32c2382ff2f00abe1f29cdc1a6f062a03077dc1df5081f64078bc1c7807d9c39ad071b83ba30ec8c1ced575063b03c2906ab4012932732b0629c1e301c28ea0aaac68c18e6063c818e8063ad5d01aac0f0a0023632832a75cd550aef01b310abd8807ab6d5318ec107dfc1a6c0850c28e86650639419620efac03282342fb2ec0abd018a407d801e2b071d039a90610edfc18e8073a403271253253230628c30aa9c2d7a063b819ef0639e9f71528106a9c01253253213230a3061f02c640b9fdcbc1cba066983c25081ab77eb77f0a38003242f72e812406ec41f350ebec3a730a6d01aa53b8061071903afa00bd81988bc48cc84484480c8cbf8195cb8b3038770bd8c1eae27800da544041a6500da8440436a0ca010e3d02fe623d283cb51c60f2c840c18770b5cc2ef10aa802cb606eb42e7a075d81db5072c4292a3a5a4d653a04f0a6bc1aa000bf0b84bf8becbac3f88a81a6107cd81c66076cc2aa30bfa01e7f06c8018be06a88197f72c003f4becbc0bf81de80e006be40369d441281cee0ed061cc9c81f340a1b4397d0ef0bfc4af4186500be4bc03e4af8bb8bdcbf1c98606fbc1bf90a6fc5e02b220bf9418e2076c01fb60718c1bed5a70bdc470f2bc286c0772002fa2262e52bd2f82ef0f82f62ed2fb7250a9541804015084410e1b21ea54a810f2b08d002a5510123906ca82fba076bc1af223a101bea06fd029ba1730abf568818bda7c654a041fb00a1981be772a951a042f6a0700f2a002f350bbd50f2944065d08c81ba056d378a4c653a0693714e810a6841a7200bc0bc4bb9be85c82c2f0acc0ac55a438e9d318ec10a18001fa2b90ed0ee2bd2e12b72ec0ee9c3a380aae81ff207da02c03bfa0e9b81be00beec2e150a010efe01c6a071981c6863f077a41d7f0e38438e20bfc81da687ba42a061e90ca811e500ba83a4d1f60ea2bd2b50a6941aa006de01fee06ef42a01e6f071941c360b7905bc1e63076cca075f2e3710e81623624067998942f29071942db30baa41afd0039caec7d0accb98ba42ab407c803969069a4026150c107be03abe0a0c83be4070cc3be76f90ecf8dfc3a7806bf019af068b42be367006ba4036e1441068a01a6c0b8b83abc0c02e30e52e50ef881c310ef94183c0630bad9cfc1b720eaee13714e81007bcad862aa0e32e0076b01d786ec7360eefc2fa906ecc2dbd0bfa03b360ee80206ab9ff4397a070bc02a50acd82ef90bbb82fa600ad0b8c380384b847b4ac01f7c070b41bb30bbb4183b0e0c03bac0edf01b2a00207afc008300ac4ae8af82f81baf07df01f7307de41a70701d2e007a4a84a901c0b0aaa4d941d61079901dec068a0cfc4cc3a652f300a8536054bc53650da53280402e95141070c41a3c1c187a0ae9419fdfc9543904027c2a30b82ab0779cce81a23078b41ee90eabd4854f01d3c077b41e29077bc036e9cc13bd0759c1e3e06ea8296707eec1a39068ecdac1e3807bbc39385301f6100150c8010710f1a03be2076ca1ee55281009e09ec1de353f0e8f019ff078ec29780a5bcdd8dec02af2b22a21bf2a6066741eb607ad01a62103b3f06bc81ee4081ba628d2fa0e29c1afd077883be852700ac4ac8a846f81af106fd0cec1cf487a532a041c286bb57f0c1afb0ef9802af2a32b01bc2ac2ae0b0681eb107acc1a3f06bb43b2f06cc9206ab018c33390f9064c41c27066b41c9ae84c8382406e890a94c68106cd89883c3a1af4a03c1ebe7e607ae888cc8c2ea006fe4182600ab82b8a84aa9807ac428760a5841b3b0bbb8207b841ebf541e23069801e2b) (cond (Nat.blt j 29) 0x41bbc0ae9c0086dc2e340043b807188010edc1c3e0073b20f70e50060f7076ec0143d81da80061b33a20e8980183d42fee0063a006fec018b069bc018ea82a2f0072ba0f0b8018ae43d380052b80f3840102a720050eb3a8a4c632a0400cea03a4393a0020e90a4f0036c1a637b3a236936a3792b20e93a7541b3506dc01e3f1c4071e81ca40a2fc306ce0386a0a3c41ea40ebf41d67071c82a6a076fc28630f0c82fb20bfc038a3077fc3bf90ecdc2bfc77f77e0dc543804036a1a40e73791a23673a0081ca20aead7b1306db8506ccc1e3d0ec942fbb0a9a0386e065acf9c1cf000abcdfcda4e84e8c68cd98d9d207088025d44c106e94a06db0306cc41e3b0adb840e1bdff02f730a4fc2065882a320e1b03af10f288037d3671a136e3640e437f37e17e2ad3a10adb5006dac025d50c108386d063f09bc1ee30ec841ba3201b2f078e41fa307c9c1f2907cfc1b2106c902f1eb0386600aacdf8df45fcd94d88da8decdc85f4dfce80e06da4c06e88706f80025d48c106cb41e370ada81b300e18828e907ebc3b750a4dca141a6600a8746041bb20f1f42ef40efd213194e810e7f42cbb07ed01e401d4c8010b7d819390ada82ee3064c5df81afc00de4dd8d805e4de05e85e0cf4d8cdf0a981b7d0097533041b630b306ca01e32079901f7c07c880366144106ee41f2500a97420455e4068d42076e438740eca01ab977906bf5dec192d06af403760708c2a260f1c01af707100a84cecdccdc4ce0dd4407bf01b24078b838390e5a41b27073a81b3f0954328041b01e3f07c9c1ef306ddc2b600ecadac29ed95281673570076d418ef064cc1b01c01af40f1cc3c70009f82d0ce45c4cf4dc02b3e181ea107888fd028a71fa07a9cfdc1ee307a9402ea118107aa00369d1015e71ea3bc3bd06cec1e6c0f0e03c290b900b85440419f0073a0287177ab8d954a04036816d36c36e36916b36a27936d0ace418428b542f07fbc1b354e4201e650629c4ac58c29d50e010be8c3c340bbd83bf500c9543043c3606bf41bf9077901fe00e2fc2de6062f02a2606c850c41cab10393f0e0cc1d42a43d20ba7d65b069cb186c13e36a56000ab36a167168274a87dc5b042e6137d2fa078c029418e100598cb8cb4cb0cc4ce4d9cda09c8594d992f439e70a0841c38202fe80f0b82fa806cc422f90bdfc1ebf0e0b88c81cb20ebf83bbd0bdc82e3006dec1c34064a81a2e064a41cf20f0a0032d36032c3631653382713650a70a0803c2d06cc060bf9c28a70be9c1dfe077e98941b61072b41cb147f0e0b430be9439ff27785a432a041beb074e0032a26f36336406cb8021d48811251310f0c29d7592c10f3d81cf067d1341bd13a322067bc016033d3260e0cc2e290afc83cf20b8a81b230f2e41df700cc8cc0cfcc98ca01c330708c28780a1c83c21b42c61b046081d760a7e41d41af40e4c86ec393306be41df300cf4c909a44f4cc02861070c01beb070c41ff8070bc2f696af072a41cba0e08c38250bdd02f2e0e6c429f90a7e01af30b98c40ebd4c85a732a04ed839f6072902f7c077c5eb8382cb75e64b041dfc00c80cdc39ba141e2506bf4033926513932c33a336070b4287206f9c29fe07fd01c2b06c843be230392d0bffc3821281df2077b81afc072846da1ea50a8185a942a04ec42fad0f3b039f10bddc3e9d6a50e811818ff72a941a05cea506810a2959c06d29f190e81a7dc43a042eb806ba002f80ecf4187f06bf02f2200cc08f1e8ea16d0ac10e28c39e900cacbd41c4c84bf48e8cb81bbc07fa41c20078c41af6071e82f3a0759829e90e1f41ae43f50b8a01c6e3640e0cc3be92e106ff81b77077dc3c2a0efe5cdc38a2 0x1003081b6f0040d50669001570a9f0010fac1c7800406512ca4d972a0400cb0bee400cf9c40bcdc00c798f90193d0032f10f5e800c6074c000c53e20f0b000dc0e2a40081ff000a50ea4f48b802ffa06ee01e75002343b6000e3bc3ba212081e776ac06ee8cc8af81fed00ea0eb0ba4ee463aa343fc844eed83bd06dbc1fee070983ca806fc4dc02ef707ef802a1d00106d082a6c0e2fc2f7c06ef81d380aea4393000edcea8b9ceb86e83f452cf3bb3b958196e070903ca60f2a293614a8106db01feb06cec1b60077a83c300719c1d370e2f4392e)))))

theorem ok : empty (outer blk 30 700 31 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H2]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 30 700 31 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert x3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert x4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748, v3294]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert x5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert x6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564, v2492]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492]
      cases h 9 11 12 <;> decide
    · revert x9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert x10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v3567]
      cases h 1 2 3 <;> cases h 13 14 15 <;> decide
    · revert x11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert x12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert x13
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H4 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_case2Proof
