import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H4.R1.H2.R1.H1.R1.H3: part 3 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H4.R1.H2.R1.H1.R1
-- Credit: @ajghergich
-- Written by the Grok math desk (grok-bot). The CC8 resolution checker below is copied
-- unchanged from the merged proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H4.R1.H1.lean
-- (by fastnormal1); only the pins, the certificate stream and the final theorem are new,
-- and KEY, the offset of the clause store's keys, is 4096 (above this certificate's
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,true)],[(1724,true)],[(1400,true)],[(18,false),(2476,false)],[(18,false)],[(1726,true)]]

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

def KEY : Nat := 4096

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
  (cond (Nat.blt j 22) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x14c2ff6a7adac10da5438042fc2a590e0185a964a05f085431805fa7cb64a0437294e010da7438054ea58a81437621a053003fb696010a900edca5040372948107f0a87538042a1d520100a875405d50c82410a85438052b96420904d98532090437214e010a8531806172d928185cb74a054dd886817edd0c8241b962109054dd086810a87438061d258ac1008241a402950d01b64320906972d9281000190c941537642a04214c86010a532180418697658e81ed9640904054321090590c8424174321090650c84241b43210904010c84c107654380421d50e010a764380432d90e010a97438061f2d0e81b64210906e5950241009754106ea5502415002ea5c01b97540906e9d502410a975380432a5d6010da97580401d94c01753210905c7952401d8c801327641a06d8c842415002d94d417616590e81782a14ca0132a36d9681008336a1d8241da7eb6b0480032e5ce010cb9758065cc842410a8732806a36e5e810feda8807b69d82410da7328069f2d0e8132ea590241b9641090432a596010da9658042a594e01532641b07b72a4241eda94090490dca75805d6a50e81002a590a01759643a07b6a58241ba961090421d4ca010da9538054ca586c1 0x432e616010dcb9880773ae6281edcba090403b72d41edcb40907b72d42410dc87580432ea620100edb63076e7adac100c8763061db2c2c1ba9760907b71d8241fedcb09043fb662011402a58141876a90b0471820f90fc0af12316513e1310030b61000f5076321806e58c82410b3daeb98a0436a1d601ba876090402a1d8c10cba858044e0c13b00976400402e591410b587ca96a061ea58e810da96380616a58e81281d90860113a444ec38c292e50842410e173a942a0510cba738041d03dc1cc3b1e00b0bf00543230402150d010fe85a974a042de5d0c824187cb64a06176d92810d87438043fb61601ed876090400a300875360421cc86010680875318043a8369d4e010dc753804b0bc75a964a04394025d50c175cb64a05d72e528112a0f40e0b94320905ce590a8112b0da9438042e94e508681ba94209040654320906550c8241b5432090432d952010cb954806d94c4241b9531090490fdba965090436a5ce010fe739652a06ea548241b65210904025d48c108752180400ca96480436a592010ea0eceda950906e59482410765218050dd94a81b95210905173a952a069f2d52810dca7380409753209069d4c82410a975480428828c0369d501) (cond (Nat.blt j 3) 0x47bd3508e48f032dd4e01953210905d52e82c123a0b81ed0bd0038ffb72ea41a94cb0b042e86fba940907b73eeac1005e43b6a62010dca98806a5f6dac100dba90046f81b491b41b51b8321760b046e85a832590e010a20a9732807727adac107c97cb43a043725d6011f6754960b042cd3002e02e450b20c3d41b61cf2c2c10a40a90261cc82411001681f016a07416b17a0650075431041e05ec1f80fedc309042ac370c8601732cb0b065d32c2c132c760a0771fadac10dc743804371cc601741cb0b05d0b2c2c11ea5b2c2c100ca96305cc6582c1fedc969043725ce01004b47b45b0d0a874180421d08601a87cb6b04019084c10dca858045842a45b0e0bd0e0087542805950842410a9654807ee594241965cb0b0590dc96280406c2b018c3721ce01006d3ee5902411b4145fc6801d0306d5150dc963804006c1251ad163445884a05854c9d82c100b06f0ac0a732180401cc848106eb98730904021d4d0107575a963a0570a87218043b69d6016a1cb2c2c1a7d963a041804e0184013913d13f105980421f72da81201ec0452586a87db6b045f5bedcfb9b065932c2c10dc9658040123177b987409044ec9380b98760907661d82410097603061dae82c1 (cond (Nat.blt j 4) 0x61da542c116000ab8888b182e0016b0eba988045942c003ae99c1160171d97ea6b041e82a000c2c05bc29829eea5d02411e6069200fba960907eea5da4106e1e300032ea4016c036a5c011e006b732950b043981885980139edcba59041ce5ee952811bd2a000acc5c43acd22c1eb73a962a04023a23b23c8432109048f08f48f88fc98098498832dd0e010a9843806dd08424126226300754030401d501410fd12f130134135987db6b0460ed2a0009640306592e82c126a12b0fc13027227d27b27f2a02a127cdcaeb9b04a8d94c842412a32aa2a400026190410c8643807723adac1129242a5d0a010d9742806a5f2dac106607312fdcaeb6b041b01bc32990a0187cba6a07ee99024100025d00c1009740504025d40410f206974000a9866046cf6a3adac10da985804036a5d810da9728045e48bc025cc841b97320905cca582c1ba9320904e0fe104ef61fadac10d87538044e09b02ac7a8000da85206176a4e811381ec01ccae82c1874ba0b065d2e82c1965ba0b0432dcc60100cb730044b88b773ae5e81d8eb97a05ce59468112c651ba0b061771ce8113f1e013c0a21ec1880079079479c7a121eb17b4c5e55137203af65fadac10d9743804365cca01 0x43fb606016a075d0281005b0ce432990e0116d2f7ba642090402990141532740b054e590a8126a00a650104365d4e010cb9538049d05ffb729424100ba95706ea5d524197ca54a06e9504241087541804013900dca86042b03987acc889b03dc8fea5ad02c11721e8cbd740a04500b964704b80bd88ecd885dc8f48d0021d510123e2f723da95cb4b04d9002a1d7eb64a048a2a72d92812740fed738045c47fdcf6a4a81009421306ea484241007984946fc1ec4a04ac2e45988fc3a8000743230489c021d0d01879643a04ac87fa61ed92c11b91b4004c9a7a1dae92c16fb72e92411b41b7062876b40b06ea5d9241732940b05823426a00c802906cc6b802fb27317f2b02762af2ad007802d970a86438055b9864090401a700dcb94045e0372dd6010dc985804361d4a0100d875406dd484241b98520904361486010261d9024128717c1a13e596d02c1853940b04bcc9f94c9902c10069ffb72d24108413a16e16d13b004285e05f4013a2e6327640a045a6e61d924100a87340432e60e011730a83218060ca502c117600b9403061db2d2c1172006d90c9d82c1167768540a045a85b06cc5c46945d868c5e46885e86845f4000a9761045021da502c1))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x11e31e41e5a9dca6a047fc032a184100ca7610479c5b07dc37260e010ea273249ec3dbfb72d6411f21fa277832960b045f44803ec7f4df6a371ce8197cb54a043b6a16012e985a973a04dd8daa5d72d2c122b3a1009d0ed4cb49dc8e4cbc3e8cc079c8a8d8403ad3211700da9818045c02b09c86a432ac0f80da9748049809b89909a401323251a84002dd00c100b43010498fb72cc2412df12037b2e516f1702b806217e00a960306a5ad42c106a23d2612620f32a0655028113b72982411ad07b3be081e4ce0db8accee8ad4ab0adcad801f82b00612a52ad06216d2f207c2a633c1400657dd72992813352a300dc75204aa85a9f2ef2a307933985d743a04023b0f12360875408045b45b88c45bc5c89fcdf85cc59cab4a80c1772aa3362a71f80001d0814106c133448e03bc8cc2883f3b72e9a410ef632ba0b045a4032d8d01dbeb63a04036dcc010cb3218041c0cae90281edca4090462cce8680db590ae82c11a132b096421804a84ca4dc86e5a0f3975ca4b06950842411be021ee99281d7ea64a049b8d13630000ba96704a98ca64320904bf6a5ed92c12a512f2a600b987506e99482411fd0ca6548048849ea1f29928132926675db64a044b43fb5d601 (cond (Nat.blt j 7) 0x4fac798029900c12ec50bb42fc01484041076008610104021d80c12a90f70c2f8cf89d81f02fed508424127c003c02ec798b9002341a81e227000c9866048e46f84f403725d8107b42837c1eb3a33663fc2f60097323047c069cce09d07c428cbb89d8b8c70fd3bc3f233742243e3393e1087530804ce8a005310104025d08c106b0f6270008410104021d00c10019cc907b0c947c0eec537132732c0a632f002ea58e0175e3751af3b40653b00642ef26c2aa2e026e42623f00a985204bd4dd4ff8ee0de4014c80c13761a10dca72804da82150860126772a960a05ccaa42c1005420505d0ad42c1742950b04ac8bf001610fe876b50b04aa4ab4ac8adc4fc015080411630032b7084f8a90ad0aa8abc038900372e5e011210dcb638049dc6dbed8c82410ed8758048d725fedac1edfc98a0402a32ae129543a4aa07d0cf4036a59413b136800dca62047c4032a584122b1f627a1af0fa22f565f2d92812fd37a3ab3e05cdfcedc984000a97650432a58e013383ab1723770dcb6480773ad92812a5432cb0b0403710d011fa00c320504336e0c87438048a49f49f88ac7f07c8acc18cdd88a08e0b9cba88b08b48b88bc8c09a08d802bc0e0278273005f04a4e33a 0x10a9631804ce8eb49a0e983aa1d6014eaa7c643a069f2d8e81a7c963a05b36f4beeb4320907ed0c8241c96eb4b0725bed2c10fec988076bb26281eafc98a07b1bed2c13300fea758069fb18e81330631cb0b0765bad2c136d36e00d2b100ca984048fc32a1d601a87eb6b044321f298e8112cba6320904cec8f4033e00c87520773aa62810fdc75807faa59241dcfea8a0403cb84cd81cd8cad02c122f87cb63a04cd8032f1aa3211a900ba980046ec3886ac6b43614820100cba8504db6e60c8241985b42b040372e9011b90d83218072d08424127a00a8434040361cd01a96cb4b06a372d28136133a00025d90c10098643045a8a8001cc80c1327650a046a8021d8d410064101040190804132f987620904cbc1c842fa1750a32ec2f51773f822f17943e531760b043614c60100be8bfc7b4c988f41b07a0021d0c0123d0602211ae58efc7e07bd0fcecc32a61601310982903dcd8428c8a4bfcd889f8d8002150d813f70613c291044ae4d98da049c2f908cdccdd2950c82413750f90da95480402d940c100a65030402a541c12f41032a5ce012201b736c2f52f01b8652ba0b040a973209043b90d8bc86dc6d803e800b6405049810b47983d802d94041261)) (cond (Nat.blt j 9) 0x1002a58ca0110ed8fa8fa4edc0268006540304c85902c1321540b054c031d8ca010cb6328055c4ddc02e18dc1b832109042a60ca012002618c410c8632804b9cfbc32723360e63f033cfba964904ce003f632d32f00975310464c3298ca013382e7025ae90e81a96b43b048ccfa400c963280503392485d902816c43e375cb43a04ce0371d4a013386c034e6573371dd658c6813e20cb7518048add6e90e81008a09888a4ef0efcaf092a98ed02c1a95b43b051217630a04027b2b50b1363a96c43b06a572cec13b632b879632a04c86d02c1222631b40b047b08b21658ca8125c86582c12bc0cb9728051a65d6d0ec14fb0a9752806a365d681521760b042a14860100365c860137197cb32a04de0bfd3d1d658ca81eda9649050b836a54a01529631a04007e009764704026191c13b9b964329051b0f96610c82413f4876943b04eb8ebc1b0df4e889c0907d2223a9087a47bc01213b8272142f51907f0ec8db4ee88953a4eec9c2592d02c1964b50b053813c8decdf10ecfa8ee90b90b69d72d2c10b432f012cc31f92221ff1fc2243794782270653b522632d225a8cb63a0404751ff4764793b31e932b1ea3293aa00f8c31cc860133833b00c763404be530f8 (cond (Nat.blt j 10) 0x14243792f84a15bf10fd824a93243e84a63f54a23f13f336037c3eb3ee012a4f80ab56e56fc3c97a94dd6dce3e25bb3f0641ba0b052951ed28005f8759642a057e8f813ac21d482010a7547620a0429001950141369754c30b05d52d02c1754b50b040188404100753060401d4818133d016a96e6a5ed0ec197ba43a051c8af005bf18046943b0dcb738041aadcc842410d87328040468dcbe43b051b0ce81c802ea5801066101c07ac1cccf0b9c3b15cd69119c35e642e5bf5b65b55ac5b34375b19873109055d5b001c8ced5d96e4000976300402e58d41b963109056aae4c8424100763120429d8c6010c7631804f892476332112ad6f00194c4410690a96518055b00574965b43b06996d0ec15ab0a96528043729960135485902c14bd1d0d428a58ed02c187cb32a041ecfed08d5fd5e36a790ec10da7218045a7cb32a056a00a9cb43a054f5d6a4ca815775a53fd57c57957b572010b8321cc6014282402fd0af42a381a69b2d0e813fc0dc751807b725024175a631a055fa9f250e8157356a5713f556f87c943a0661ed0ec1425420010b0a9caa031d90e0153e3a60dc732805cc72c2c11ee5bd0ec196cb43a04fb80372610187dc96a04ff4361cc601529 0x5085d82c15ef4080a8421806a36d92812e056f27654cb62a050074edfb65a0553718a810ed543804084cb62a04bed8fb6b041b83b610e0184dc62a040009754505d658868140e621cb0b0534a45f4566552c00361d8c1552c58592b9d32d8a81fb6210907b5fedac10640ed743805d3718a81016f0fd772ba62c14625af1b7fba876904edbeea58641fba962904eccab98b14a5d0e58ac166e078759620a05d4e586c1476ba643190402d90c41fba620904214c42012ef74ca62a06172d8e8147b0dc852805086582c1f6421090616a50a811401e9431760b0445a93b943057d3a53a45fd1998032a50e013eea7d92c1010c0ef91ad1b2a5b2cac15ee431960b050d0ce037250e01257ad8e97f90d56f478e5d32cac14335bb3380a97318057b0c5d0828146c642cb0b07ed90824187dc64a07b73edac103d90c4241b64310907b27d92c123e2342f35a90ec975805191d4e58ac146508532080616a50e81002cd2ad1ffee61da410021cc82010073214056e41fc0004320304010c8141003210104010840411235a95aa5aca432109056b310c84241e43210907d0c842415aa5ab5ac5ae0cb94380448d6c12fa1da50ac14d1f928cdc5217b17c53a3f207f3783f4)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x15390621fd5340bc340150c401087431805d532c6c13e6011f93d4ae11a4ba14d535300032d0c6010fc6b606a5f50087532052dd7d82a92d950ed8538054b001cc85c10873108043a034f9011fd18d3c53b800c9721804325cc6014ab5f5253b9362315aa97c9d532cac16ae315420a04ba0390396177192810e601950c4241431520b057ddd4b2c2c15fe620011d51b138dcf298a810a4fba9329042a432a4c601319620a040153858dd1c12f98ad0cc283eea5964132c5f40a05e7392bd3dfee990a41073fba651904dc8cd49371524520525011ad3e6a5b2d6c10ae6a44e221e2f85e03a3522159ec3725d2015fb975cb2b065f2d96815f25f0001e094ef4f7197b41b034fa0054211053f97b9798006c06d06e0b106f0700156736742168c02d90941153cdce58868106706a00c6425042b437190e0100bd4be002d50cc166b019bd6d53b4bccbd89e53d0017d007532704371d52010dc7508044d00371d501543761b0437150e010cb5438041cc1852990d1386a5b2c6c14e10774ab0dc984804eba10e58ac10dc84380430076430058fdab99c99812a58c419c1d98c189d988000b64330418caec02d951c136f3d2999a0ac17a0ab50a98f4036a1841 0x113dfb421090432e50a0100fb94504056f5aa0eb5ab0b41615750ec4790ed0ee08431080507665ad6a200a973205adcdf03b69ce0100da761043bc84f772a0f06ab0616be0ff0f70f10633b13b26606fb13136709ccc2c82cda91a880b97531905d4f18ac16b00e0743883c3fb150a410fe00ec750045843f803b5d5810ef0f000dd84e4572c11c95ba829d086011297344cba7dc64a044f406ef6f073216300ea02cd0b568806660636740ad5670a50f30ff0ae576194859803d02a855a1739421a044e21f72528194cb62a044dc3cc06fc63f4225a10a55a267266a003f1d9c48066312fed90c641364ca9fb6b0439bb7f2a28100da863055e57e806bc62e5780ea57a0a05776f60ff4260094325044dc0714cd5b95bc4954e4dd02c10f60c6582c10b0405595bd4e81e07a9cfc3c990f2cac109812412512d0189c4abed90ca4112a00025d4d4156c123661675677543762b0450ec743cb2b043e42a10c601678a8dc74a057f8dbc053f6e7009743004800c974704ce03efed0c42411210fc00fb64505bd43fdad01d1acc3f006224e56246eb00853110538c3b614601115803dc1a0da41a58e9af58e1985b8001d0c481365b543109040973cb2b04025cc941) (cond (Nat.blt j 14) 0x1859631a0403b6594168264bc9d7e971da5ff000624c361d460167e5be7fa6f7767247a94cb3b054650c2810210f2cac10d8431804f2dd896c436a546016bb63a06706f16ea50ca4107185da94a0763b252816ee000250c4812036a4c60156a4f2cac1519320a0400617eba7dc94a059b81a02a1d4601759431a0405f27b4402a5d460141ccea7fb5a81517320a04189f93b590ca41859431a06a17592c10a8510804007431080401cc400100531020590ec86c1087510807b2c8424121791e983ea5d60100c974505c92a7fada8151ed9cb92a5d943a058e520a87108061e50868101d6508681759321a06a532cac120be83fb2a2015f46750fa8758055a6a3fada810feda78047a7dc93a0724facac10003fb2d41ec9fb6b07fac84241d94eb2b045943cb2b05d7725281d7ec94a050e806ab7ada7d943a05bb17f0000fedc5058effb72c641fedcb2907fb72ce414b33bf57763142b1a1630634635876cb1b061db2cac1876cb3b056c02a829002d0c9410c6811c51c91cd9c01a6e990ca4106a06942c3a352712657806306163c0625bb021cf2cac10640a5214953f15cc32a5d201335ba9fb6b044cd39403eea54113367a0e112a5aa0b51294275b5 (cond (Nat.blt j 15) 0x106e0a8067421b20b04073d35cd87101fd307c0605a306500e6b0219f25f2992814b90dcecb7340a41772fa8ac106607c45240b581e5874182926c062061dc0194cd406642a00cba26044b460609c90a1dcbe42b07b728864135951e268061cc010032ea54152e3c185096e9884241101f1028073200ba98205ca81e9d0732090d9731804c3405a36a1edc97690772790ac1dc9ea2b041d7fa88424100b620305886c82c1546a0c461f2592816b620325d0e0112ea5d8a41876ba2b05c9419c01657e3317620a04150c420102ea5d0a41974ba2b05bfc184000a421107f908424142ea41a0403fa91410036f9565ba9642905cc8065586592e8ac153f73002ea5cca41973ba2b05bcd50099425cc82010a732080431cc82010d73208054c801cc81012615326b0533879743a04029d0d0100a753104031d0d0100d74340401d4c4c15200087546051b8be99840190c8c17bf643b32b05ee8031d91011b1643ba2b0402d90dc10ff7eeedcb3290598bb72e8a416bf4b9ba96329042cc029951c10d6e07952f5280dedaf0e88df0e84e93aa7edac10189ca8d6d72a7adac166232246562c5b15306b900c87450419088ccedcb209058c6c82c1643b20b043658c601 0x1063cd8909c08f800f60ea7786235be0bc77500192e14321d4e015f4edc876905c98037260017ee001eda94032ea5c16b66be00ca96505dac0372e801063e018760ea9758045955b1ccc3fb6ea01a9dcb6a041875a9ecb6a05ad58d0037260817317be126edcb219041925061f43fb692017ba7e30b20b3721b20b061dac82c1a96b21b05e95bdc187e06a00b7321043e06aaa5b2cec11444ac06b876b42b041a545d8828106713e012b1a02e5d0ca41a5d974a0497a5cec86c17801d0c0c10a543080500a85408042a150601547310a0551d8c6810f300baa9765ce81a4d973a046543721b04afdd0ec86c1061b0294c4201061c614e586c1061b400a5431804290c42019854329051fdcc6c82c10dc854804186885cb73a04006295bd53e25d2c86c118aec7984a018b6061942a14c201537641a054dd04281641b20b040973b20b065f2d8e810a87308056dc4802f01c145d0c2810ba0fa0bd003d43e616588681a96b42b07b72d0a415ef46207b01add1c018a0060b599aa5fadac1eda976904032988810fea988050ac036a608176500dcb8005db43fb6e2016a37650d975480482b65a700732020569c365c82014e914e5ada97b42b050c773b2ea81))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x15306ea1b400d87520418a8061ceea1d0a41975b21b0598c7cb5fb2da810d7642804035d9101065ac35d086010003b72cc1060dc69028049448bb72d5241060ec4c44ca486c82c100cb52405c9dd4e486c100b520304183e3ba062e8e0c183600eba90044fc3bc4ac4e0013d143a2a56d0ac13603320a8750804789ffd46588281065e869c18e7003943cdacc186a0038e1ced0ac114ae42a1cc6011a97fa0638c1976001d90c6011ad1a66ae1ac0e07f8a93b42b0419731a6063800522066888d44e059402d908410720bd169110c5882c127a27e063856bc59c5985c85c45a4182762116a1fc4660c8751805899c85dc91b85d401b13371b4061956b41869061a8186b73201bf82eddc02f93a1bfc18237c2f41827060b1e99d8cb975a43b06ea5d4e41a97532907fa90ca41060803c0db80150c8417f87b10e6dcbea4b04581fe43d0032d0901421ba0b065d6886c11233f1064e0186b13a0018657bd72873c06191f9458c3903843c43c03f44897b4019080c100a642107b7290a411c18a3a97432905485882c10cb9748041879ba97529065d6e8ac17f213401cc48064d402ea5cc1973a21b065ce94ac17ee26900a521305fa09b81872752ba0b06a5d50a41 (cond (Nat.blt j 18) 0x4193e0b5a94b52b0402743633a2a96b52b045ed486c82c117b0b7065c47bcf739641a041820a64b21b046067b00150c081064c81933064d1a985be50ec82c17bd064d8182ea94b21b05bed4e504281068f40543621b0550e486c1064e1795946c82c1a95b21b049ac025d44c10019655441fb062e6ea594a411872b733306d0097311041b40965ba2b0610ee8ac1749653a04ac94c5882c100025d4cc12f006a987432905bcc01d0c941009743104021d91410f600764220401d90c8100643210418818a51f20ee1701ea062a868002e480c11a00707c2d5a943fae5e017e0743920b05d0e486c1061fc18a42418a573c1e700feba50468078dd0ee8ac1873ba2b0658ee8ac11770cb741805d258c68163ba21a04e3600c5ec54a206389eac18e4007d0780b063b25d50ca4100a9545042150c201179731920b0467a6062fc0372148185dc74a06172a528174cb63a047906fd2d001e44784b353e1be018e9a981825064e0361d5201334074060fddfdd72d8e81ba953290419b90fed848041925577549631a046e09b5524c428184da93a06a4ec86c1002eae5d4ca4136706b7fb016f02a82e188007317e200754360402dd5041296e4183e5e7060c2a372da81 0x185db63a040061e418e6249b059c5012d12ce1ee90e81163fea430904073ba42a05cf2d0a81ea42109044f80269331066b5cf2d8a8153d621ba0b044c418651ed065f8386172d0e81068cc3962ba0b044c04f81aaf0668418783b7065010d1289d5258ac152a065fced419a4726001a3b76ca54310904ed8edddde5ae952817f6066b18f8197b069d419b27f4317650a050c5942c10619836590e017b65ba96c1fea520904037e1216b326a00032d890100cb62604032dc90100cb92404032e498113d0098750044841d1984196f0639c19e813d060c83e1d4e0106194196d062c84f41926063b8183087feb6a061ffb5a8100dca80046f018a22691651ea1e70b200edb61041a68065b07d802dc80c10771f60e600db8420419b30a9720804197c0da971805acc18240637e53418fb7b27bf76523d063d81e1d907c47f9d6e8868174ba21a0419332232a912108dd0de8720db1cc803b2525ae94a8164ba21a044a99f819660668421d04201728061541620b04182f065bc1830001ecdd0182a754ba2b05cee94a81067e4494dd8197c00652030406e9a96b20b047531960b041d41a6a0bf1b000b420304db6ea550a41067e819f372433e061e50a8dc0025d0841)) (cond (Nat.blt j 20) 0x419bd876ba3b041824064f418fa076320804193d063e84e82c1c3b10c1c41aff7e62e82bc50aad3f6990c424107506b8c18276f13e5010cd138196a06b81fc51e8d06bf0206599eb4b0a8068ac04b974ba52a041fc3e51c01a311048818f10d965480596e886810692aa001d948201068f429d486e82c1dcbea5b05d32d4a8101e8cf81085942c1061c002ae061c4193a7a10001d950812e596e92c1001aed7b42b62aa97ba64a0433b3a642109041a78064d12e1cb81ae32e501fcca2af5e022f1aa5fa4b797ba42a065cae82c185d973a041a019e81a5062bcd0d8720804011b06b9002ae5fd2a907643080468de37200dd019fe3f84419b27eb964ba1b04a996dd5941d9042011a006882506e82c12dd4e506c14ab181890ce5ae90a81785ef65ba92c187cb42a0617658e811419bb06288000b6325061f2d8a8140361c8601066dc187e0018b2066f5d6e90a8175cb42a0541710019e00a90c19ba066f4ab10981e01816263427d96ea2b04006b90aa9bcddb019b076d061e1e9c19b17300699d1f52e01a3a068f00004310504010c40c1431ba0b055975ba4b041aaa185525264317640a058c6e82c13dec8281395bb019b4066a419b1061c52c419aa4b2 (cond (Nat.blt j 21) 0x4ca8197106cc8196f0669405d1b5ce01a6f4090699d1d01ae02350fa067a48d819ff0fb06d941ae7065f81ab206cf819a0069a41ab90e41f52b120506c9018354a0552841a77724069f81aa006a841a7f069f41a7b0700ee066a802590c010ee132069bf65bad6c1132feb520904006c9c1a68069a51e01b25b943109051e1cfc1a6b7fe069b617299281069ac18f106dcc1962060c004681eb1cfa801af06db4fa474670a743180431d0c601330065d019761019f100c87320419ebb9873290403e67ef2e85f3063a819613ff064ecdb8ed8db01aa536a36b014e07a1dd9fbc4068cdfc14ec18fb060a94f01a347b3010e82fae5cc4241069adfa41925069b419e6067acef8baaea58824108196653806d914e54d41a2b773068bc1a30068c418f8001a3506ab818f8068dc19b7063dcff01b33068c0fe41aa0081af20b746b73206980d88046d9543109051b41a636f0069a81a6b739521a0404262b706aa90cc19b306cbc1a7c06999fdaa5ed52c106bb50cc0067e418320a00619c1830067841a64061bdcc6502c10019e21ae0ba985804ac4032e994100cba25049e5a8c19b80ecb98804ae819bd1f9066e818a2edcba39041827066e3b72e8641066fc19e4 0x1066dc1a387615a9069a21ce58ac1063d48f82a005bc37a37b328068b1bcd4c5c82c1067a8014c840106bb01aeb101afd781b2942606ec1f00dca72069f6d8e81068c81bb13e606989a91ac00541a7472372672e87c963a061f2e4e81066d03f7262011019ad064f08721ba631090493ac2f56fb5b2feb4329040734a95cb2b041a3a3b36a8931b40b059ecee0fb0ee4ee80064db73faea8135bebfad08241a63b42b0400d9751804186200d97520401d94c81060d94c5902c13975a63653663b96bdd7eb63a0419b40e02c8a2e90c424118036a610106d996f41a60064abad0c42416ee065edbc772bad2c187ca43a04000da973041ae1a96db4b041b3f06dcfb6d0ca416ff67a62406898ecc1a216743760018ae062ac1874068801a2506cf81b3d621b40b041abd2b906dc19e002f75e50630e2316420a041abbda942090418aa06db41ae5067f19d49f81af006c8614e50ac101bedbf0cc401d90d8106836418182d14bc91b837a956b063dc1971063e01973068801877065d61d32cac142c06cf558c1b2d0609c1af22e606bb018fb671065b01b69063e81ab606cd8006bc81a64067b0192c06da01a6506ad403661481069f90a8bfdfe819ac06cac046d))))) (cond (Nat.blt j 33) (cond (Nat.blt j 27) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x146446e081b6a0ab06dd91cc2b01a2006f070070817c85881ab15b30ae002901941ae306be5dc819e07750fd8758044c8bb04fc03f72101081901aae3650ab5b00019337a606ba90067f110761400605207eb52a241b65066d01abf76e08ba06b41ab21ae068c4e06bf0056f0609752109041af3064a019ba0c19307a36aa6e806b9c19f9068bc4f4e76f87ca42a044dc1fc1840edcb43905d06a9ce6f977a064d6172d8a81067881aa3721940b041b7376a135001b6906fc01b68067cc1a7406da9df57941b6b2d7d04d4294c8201a5cb63a0404e406c901b6806ce81a7106fb40062cceac1a357ba00706af01d9082017b8ba42109041d950a012c1b2066806c90675ca42a042774131067a81981c40401a7a3310775370001d95101063f87381a7806bf0cbd9914d41b2007575cb62a04007806ab9bdc02a591410639aa5ad52c1a96ba4b04dfcfb5bd82f4ee41802c4e7b226b4e406df6ea5952410065423041af563d06be41af8281b2a0b1159e03e1cc601066805c81ab9141abe0614f400965320436594e0106fb9cb08fd90119c2841a6f069a800c18f200cb42504c889956ec197f5bc001aa706da16ec3e4197e728264eb4210904006cb41bb4 0x166375da93a0598c18f7068981b3b068881b3a7ea061f43d8360c4201070854c8ae20e5086814b74ae4bc06d9d2e8006bc418791227b606bb0187ab987429041bfe52f0c74218050d50b9edc1a720fdc7380403284e0063b81b33067ec1b342770f906cb81bea62063b06ef41bbf0018f90f10ef061d4306fe82067cc1c230679ce90fb81a397b106efc19e806bb17fc18ed070a938800e206e881c2106eb58a8d981be036a06ef804f70c96428041960068f0000cb64604032d09c100c642304032590814f1068dc193b001af976206d064c81b81bcfb50edd904ad09ce0af0d975280418ef0af00765220418e46ab24707506afcdd8606fe01bf706de0c801a6a070ac1ba3061b41a34733a8d973a04cec19b8061b819377340a83108041bbd839621a0614e58ac10b806ea5600192937e6f873200193f7b26b96f706bd81bb7068a1de41bf1068f9cc5d62a77aba9720904df04e9de81c01b2177d0ae067a1013b002f98b4fb0fb5d902a41a3c1680b306bd1b00a432504262b7af4ad06895dd81b9ddc2b1de02b5dec03c1ab56656666b30b206db81bed06ac0da81c21729006d1550962a3e83e9376217320a058a81a7906bfdd814dcc4281068dc014c4001) (cond (Nat.blt j 25) 0x418bb06c9019ac37b2f6060a8372ea201066b92a019af2f6066c01b7d0052105041b6706a8c1939066c8bd81ae6068c51f81abf6750609c1c6d4f30ea636b97510904182c6390d8510805ae13e41c62859421a04be13bd3f41ba84fb00be41b2f06cd01a2206cec1a72069cc2ed2fc1c0182c4620e45ae0672306c1bf736c069848c41b2006cd81a60232071f01ab506de41be906ad81ba008192606e982c0196316f06b94186a0020af43306588192e065ac1c3f06b80026d4d1069f41a2c3cffd7ac9ac2070e4196a27406afc4016c018f3061e09b6176592814f430006ea4192d00ba6570464bdba65109041a6727517b06edc4d2e9484241dcaeb5b05d3294a810001d9448175cb21a06ea5946414ea171d96eb2b04000a6425058d4192206ac0063f5bb0062103043071ec053117306e801b7e014b52e61f6a528147506aac18655ff57d621b50b041c2406be950e586c15ac0608c1b7c0bfa9cb65a044d01b7d001a74007531704e269071c52c802614dc14ec081bad06ee52d81c6006ee01a6306b901a7f6354b406fa8197e069a59912d4187f06fad80720709129948454bc4774bd4be4ac0039c1b2606a95ed452419f1061cc1a6243d6344734b2 (cond (Nat.blt j 26) 0x1071e49cc1c6706d06ad41bee33a3322ac07188bcccb41be706fcd9a81b003b697ba65a041c2ba652109040073a51885c12c9795847566a081c7526f4a1019b59b8226c071890d81c3d681c71019ed9d9b063ab63add28132b06f9c0065e8ba55d41801ce400974350402ea5dc1ba7432905b1d9b801d084c106dc5da8c828106e82e5c8424106e881bfa06ae41c30a3d972a043fb68e010083b9070b41b73070e41ce0070e01b7806b8c372992010dca748041b6206bf5acc1921a76cb2b041c39070e81ae606bd96d41c3c067aa9771d281854962b0429508601001abb0da9848041a7542a0649c1cb106ddc1a6942646a06ab81abb060cd1810b44ec1a6adcaeb7b041b6d5af06dc41af000dc756058cc985ca74a061769d2810dc8518041bb0069dc0361d1010d8421804217e070e519406313fa63243584ca62a04006ffc18ad0709153298a814320168c98498c994380dc6a5ed96c106f9c1be5005951b96c425395f306ba41ab3019b0ec0ab85d81c3100a962504193c069e019a006ce4aec1b3e531101a6c06e94bc4ba40372108106fe12c8b8c1b7d53d6202ad753cb2b041ba800badd810e40068945e90a003aea541064d08062b81b33066b8372d8a01 0x41ae66300a9421804cc87eb6b04206e801ce5641c2406efc1caf074ec1d34001a2a065e47ca1ea592814e9070f802d9054162d5f906ffc1cb306d8402d8844100a764605ce86b45a035ac072b95b57e16d373fada815a15b15b2001d2d062803f69d6015aedafec8a04006f9c321d4a01065b9fa5d6a58a81072e81b38074ed7c29f2592810055220dc8658041a6906ef400f306d9401d0c98106d8c5c80321d84106f8c021d8dc10dc863804196506ee03b8032f330071a57fccc8ccccd0cd4183b5b2071901aaf3fc0683fea63cb2b041bbd206072b5ba00259494174a962a05ae01b6e066073881c7fb654329041beb06e9a9f2d968107484c073e800065213043070ec006bb81b3736c06ee0fb800dc741804306fe41ae006b84d88da8ce019b00d85438041bac071ac1bb106d8d6901b61071c41be243306f841801c73001a2933b00dc870041abd00dc87705684d8429d88601071b41c41c685223335ad5f15f2073dc1cf00da7548069d72cac161d2a58e8174a631a05d9c006ab41a3a2a006f2fb067b4bf01c355eb2fe13a320281ba93750ba9848047a11e07a47a8186c06e85290c981ba73e346406e8c1bab06ec01b7f06ca81ae76791423b56b4))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) 0x479b63b29a81d8feb6a07b2bee6c1639d8fec6a07193acac10018f1061acae08072ac02590841864cb2b065932cac1629edc9429041abe87a943a06a3725a81071ec006bc01aed071e47f41c7a181ca1018c09ce1db252c143e001964072c5b88186b2aea73cb2b048076ec4072801ae306ba47e658ed0ac1965b42b041c28076d41caf232001d2c1db90a072b803b706fc1ad41d350729c3e1d0e0106a981c7b06fc01c2e070b21f6a5a8187dca6a04cf83f72a2010769e9932cac1075fc1cfaa74cb2b041cec076c4b062e81d25964b52b05d6990e810da6438041ca40729856b42f26ba0769dae41a6c07584019504c16bd06fb01ce226074a652a0769bad6c100973a641a04a964b21b057e00073a81ca0074e8dd41cad06f9802e595c13037259201229972cac1072e4369952016b36a973a621a05ce994681da6eb2b06596c86c15ef009e01cb4072d8874c952a041cb123727f96c1208bca2f92792da881c2530d025972cac100c9655049cc1cafc95210905d2a54a81072af6a7ad6c100965030403fad5412272f1fe52109049c19e76a794ac106fedcea48681921b50b040073ac01908401006421204025909410ca96280592a58a81072b402a59101 (cond (Nat.blt j 29) 0x13faca7532904fe05e1d2a4c681001cfa66b073e52a81ae7004b44a04981c6b00dcb70043fb6de01073a01bb6073bc3b82a58860100b962504507390321d5201069ac1cbe06eec1b6a1f4073f9bbae6190a4106ee69f219281065801d69074c01bb4078dc000c8765043bdac81cf613306ec81fc1af9069a0b861f2e5281547621a05ba001d508c1005421004029d5041075981d60459e81e24075f01ca8075f99e12a98f01d7f759320a059cc1dac00b93210402e5084100cb325049a9aa81b3a073c41a4a075bd2b41b2806a076819d6a3fb5a81a7dc96a041a434a9266062bd799da7d643a059e460018727f6531a5c963a0697590e81963b21b07593acac167400192c6ea5a7a7d964a069771928106ff86a49b18ac3858ed9c40077b420758c1cf90bc5a46e9072ec3840064a0f0669c6101ce406cb48f402e508c1975b42b05adc1dec019075c3ee590a4106bdcf7e906eac4072d81c37070d400da731805e01bf81d8c42010c19a16990e810697b3075c0dfc1ced3a00f606d074c4006200dca640437298e01067d47b5cea98ec86c120929988b30087c643a04b662fb943290524d8981cb4943b21b04b06ba836190e0106df41ca887a643a05b6419ee 0x1074a01c313701760b6a7dcb6a05aa9cc1aac1d69067b05012c85074f1aa5cbc1d615a863707aa41e21070bc187a181d2d0788c1d68078954d13957869721d281a5d964a041a28ed9632905a9c19e8001ab00749d3cc1c6a018e6e61d8a41074cda8d2cdc014cc1df8068e40daecb9a05ba002d084c100b62130402e484c106b16206f075981ce31650094321041abf079d40372a1010dca848041ce2072ffb6a4ca41072c81d2f077a401d0c841069dd4c5e206076ec02d94841009652104e4418ec07e1a31b9ca7eb6b05ba3fb2c82416224a434077d075bd4901cf5962b20b059c800a77a30790758612a58e81060e5c993c5ad81d7406aa43fad9201075d99bf72f94ac1078b51a11a41cb9076843f01d944201437651a06546c82c1076fc1dbd076c9c89cea54681121eda952904488ce848c04a73f073f965b20b041d69079bd1b400074313041920777079076d81ce74a1665edcb529041b2e16f5f24741832e9d2011a6ba75329069f2d4e810758d4c6c82c101d2a54e8116b531920b0418b007653180471490729cffd0800072d41d3b323873a92b04ac01d282be074c41ceaeda920904186e594ca414746380096203041b41ca206c8458a4c6c82c1)) (cond (Nat.blt j 31) 0x1069901d24c97eb6b0405f66a506abc3076f81dbd00eda85041d0ef81cba272001dbe074ec1eee074f40369d581079903694c601079905127068e1bd01a35622963b20b0421504201417630a0403bb62a54a973a06972dce810dca548040121341b1ccd406e0f32dbac85ff07984186700b7545041a36badd681076bc1e37076c2972dd281074b81e3b074c01e38076e149818b1437610a054ea58681961b20b04077a67a0757bc0cba84804186ea1d8a41076a01da9001d7106fb01afa06185c9ee610ca41776001d3c1c1d6f06fa81af80dcb658041d6006fac1ce907a89ecc6f41aec00da87606a361d68106bac1e3b06bb2e6150a41078cc88a9761d281001d6c6b95b573f075c59a14e21dac86c107ae01e305b5070f81d3c00dba42041d76078d01cad5bf157ae90ec86c1078b0183200a5436053078d17a81d64075981e3a853921b041e36019a57b1ead79515bc075897857b56fc048508e07595ac9ce01d6a53107ac81d36078b818674ee4e566801bd0306e841af0076d81e756f7074b9be56b4eac827800a764405dc4006bb41dab078e56801d31073d5cd519c1eaf00609ee01daa53f074c18f1ab8006df41aec076cb6d90ca4100b64350418ac (cond (Nat.blt j 32) 0x47a0688036e89810076410041a7817716917c06de41e300a96308041ce90064302045e49078a01da5078b41f381b90769c18710da7418041e2e0649ca4f307ca53d0706ef01efd067f550ec82c1079bc307a8e9b2d528107a8c6ec6fc00f8dcbfe5b0402d948c11f3079ec05ab196d819735b85ba001dfe076cc1dfd073ce61ed0ac1070f96f84ac067607aee61d90a416375bc004841dfc075e41e2107cb01d7b061941e23063f16d13a01e364e92c1e7a73a961a04667e5ba071b0025908c146eeda942906506c82c173a941a04096b421a076bad0a816e700feb4504000cba70041a63a75b42b059cc08764329041a3a6f807ad9ec47a43aa59201079881e639876329056cc1cac5f92650720097657041efe079b41eed00a9752041d6c07cb44074cc26b70710a276976706d801e7307aac1e75077a81efa002060a8f947a01d07cc1de7069b01d29241d2b0019205b006ce1ab5bfc052706fe58942a5d06014c4081f018fe6ac06cd9bf40081daf6fc7a2076d17ec1efc079d01ca206ad01da0076ec1e79073c81e7f6246347f407a076ac1dad6366386290639d8adbf40076ac1c26075f4187b26a71c9c000eda97041e81cef76137c07c0780dbe42981c24 0x4f06ba41a3b4b0079fc1d3b22c0dbf98e95f81f7507ed48bc2881a6d07ef98d08a818ee0a307dc01fbf07ad018ea5b8b965429041fb90088c02d908c166a06bc772f952c1dcbfe4b05ebb950c424176806bc41f6a546421a041fb71a7078981eed07ab47fd4d90868107ec806360c1d81ce306bad8c4edc7f044a7016078edea0182e07981cd81981fa8078b06118d40190c481074073841ae962f3b51fa876b43b052900466431b20b041abb0d28807384f66a6072f5bbc062d068ac1b2307d95e8dbb81ae41f500190c4201481ef9381e337a067c00dcb2505c801825078ddcb88906fbb70842410feda68041ef507df41d2306ad01bb007bdc1e21078f06ce98f086c107bdc1ef91a400a96360419c2a4c42016af7bfa5cb93a045fc1f2e7ba0768bb6590a413ef07295881393b421a0773ed0a810feb98805cc403fad1c1001e2300dcb62041df4072bc1ba007cc803b6a1010e8077d41dee00a875204000edba104a06de41dfe071e41df0071e81cab071ec1b7c7755e3071f435d90e011445e47b5fcb210905793b7f2e28107090007cdc1d750eb0730f706ad4000b210505d46c82c1985b21b04ba4076566100dcb2305b943ddbcd98978e592c82c10ac)))) (cond (Nat.blt j 38) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x41d2c077c01d2d07aa8187606e801abc077d81df300372e520106ff01ea100dcb92041cfb36f070a40372d901079c40372e101073e81cf806dc5dd45b2e61d8e41074a819f5987ba6b04036ea541073e01bf97f2073e41db0631660073e81ea12e0b75432904dad3c01b6f4e800dcba6041cfb2ef2af077b01b7012f075e90cc207690be1b8819be63d07ed8197f07ac019a3078bc18b5062d80101d81afd07de418bd062ec9c01eed07eb01e6532f062aa9772d281062a01f3f3ae061ac1bf707b8c186206fd9bb83b25d20100407ab11b41b31edafb9b043b41def1b307ea01eb6061d829d90a01204e8c001e2800da871041e2907ae616a58a8107cc1b9c1f6807af035d8860107d94e981b7807abe58f2cac100c9765041de81eb07abd0a4186f0dc94280419abca9fb4b072a7ad2c10629c182d071cc4d7ec96a040079fc1a41b242a6ec9fb4b04a980565567568081d71564060f01be1079981e386af73d06f91ef418e906c07e8c1ad8b4006fb01a234ad00eba65042bc1f7507c8c02dd91c107289330206ef81e63072f81e35072fc1cf0073801be17ba6280738819c1ac1a98a9fec1a18ac1a41c6c01ec9ccdd81ac01c01f10079ec1df807eac798a473 0x41db3079ec007de0d881fab378067bccd402d94941001fa7079b4abccc5d32e4a8107de41fba2b800707c889e8207bf41f7007e841b81c304446ea07c841a35067e81fb907edc000b942704407db81f7f06c3fee58c641fb92109041efd6ae067d8006d848f8bb49d98e89b09a01eb107ed01ae6261074e80062f419b36350da7428059f0307bf018be0672a20da9428041c3706f063d8007bd29f2e528107cb028330080a0d4bb81f760860c7d4c841cf5079b41f7a074881fae07de01f27076901f6d001e7f07fc01f261f4320076881fe907de41f770041f32ff07bd8021d0c81753942b041bbf0689c007db048418f907db41ef807dbc1fb4067a81fa707ea552a58a8107dd41bff07dcc1fe407ebc000b9643041eea06ccd8b02c81f72081eef1ed2302672bf06c948f81fa623a233001fe107bbd1a5086d42c1062b818ec07ac4407eb81a2107bb01a227c0258c8c110188032a50c1060b8ef4186d072cc1901880079cc1dbe07bf01efa271da9eb4b041eeb07cfc1b3307cf81e6106f98007cd41ee407ff41fe32b907b8c1ead2e806dc41f7f06dc81ea8067f8fb45d47989ac31d8860107ba018a8078bc32a50a0106dc7aa7ed2c106dc80076b81d3b322) (cond (Nat.blt j 36) 0x53aca881dbb064ad5fc19140cb9418041f6c075bc3fae5201278daeb94a040259048107ef002a5908107fb0ef88190006421106610c42410a088021d0d8183a962a041f7940a001c762660a1cc1fe217700b974504196e07f881e6d07f9c1fe407fb01dc1ffe001f330b2681f30fb96329041f6207dd4607ae443b707fa0b981a652a80da431804182843a962a05401d0ea4ac107f88197a78287c0019f7077b01981a4006028010c8401063fc1f3f52e06484207cac2a81f282e5063078c8018287b33000964360419e0ea50a81069c01ee5768320a041ffc07ed41c2153a942a045d8006de81a81b7c9742109043e9d06a001f36101b7a2773261356732a12b407fb418b7079fc1f70069ac03b6a5410a107f988ecae858c1b6b060d93f01ae2854cb2b049d09d8007e841fb132a32607ec81ea707184223107eb4588193a0a1b81fae07ecc1fb02be06307ed81fea07ee0007bfc1f81efc27f0a9431805bc41a31fb96209041fb333d009d1900fedb5041efb07be0d07adc1e2207d801f3e065bcad4ad81ebfb6a4a41feda9490403ee59413610ea4ac1063bc507eb442c18ed3418eb2f507ca8bf81fa026bfb9420904ad0c8021d08201001f2222f404 (cond (Nat.blt j 37) 0x590900a1d53f4287306ad81fbd07cd41f3307ed01f6907ecc6e002be57d51906dc0283f06ef82861078a41af107ec81fbc07ecc1f3407cc8017c07d981f3107ee41fed0a3f8d941fec067f4b141e690a0c8307dfc02d900c1440181c2406db41f3206eec02d508c107088282e07df402ba0a1bc01d8848106da84a6cb42a069f2d0a8136f0a0ac007ddc4d84dc770187f96b542a04476037e07ed828291bc1c1ffe200077d61dad52c1077e9073e07dd04d028eb07788187cda9e42b04918025d89c12b14ee921b40b041b6137907ec428241b7a7cb52a041ff8521b40b0402ac078e0eb15ac282107fda9f2d8a8106ce41b3d06cdc85d94281077b4007ee8369d4a010a088283c06efc369486010a0f5598282aa5cb62a04282700a0779e1da552c1077b21daa52c1341f650a2f0727607ecd94ed0ac107caf6bad96810cba758046f29ced0ac10a088b8658ad02c10618405301428b3075bcbfc1de05b163320afc1ff000283c07eb01fad20196107df76a7952c10a2d39508424157d078bd4c6502c1739542a041ee152b075abb6a552416210a2b41fea07ce4be654ad02c15aa001fea2b73a35f662b0718c1bbc07ce01f3707fa41bbe071c41eec0002d0c841 0x40071a01c691380a0841c6a9642109043be610842410a0944a81a2306da41c6a631863942b04d00eda74041fae067a419a71e207fbc1e6a0729d0872c2c100eda86040310c941074f0e9d0a83b698e010fb73ed2c1066f819b706806cd41eaa6a80a2d01f673b7021f710e81a6dc42a04282a07a9dcf710a810a2c03b5cc6013b20150a657012b066e15c8c9c1e6007eec4b828b806cac40a4c802a1d4010a4caa172cec112d16a0be37c067c41d32000329d9c1a75cb3b04fbc03f7290124600963250428a7681ba31e9f210a81dc8fb4b041fb33f23e316607d8c02a1d1c107d902fc007fac1f6307d841fe207f841eb70719c1e23071901e2407db81beddc9eb4b041b7ea7c942a040141fbf0da8658041de307cf4032a1c41074e01f3e0dca838042a0007ee81eb0071802a18c601077ec1c3c06d9c1dfc070e5998c9c036557207f841c3432c1420a3f83006881f6c07efc292407fc9f001ff36c283c4e6081fa41c1bf206dc01c3570c905062941940078a4c0a2841b7306bd01be107efc1f3707cd41fb607ed41eab077e01df70040a3e81ff164283a4e4081fa2078a0b0a2801b7206bcc1be007ef81f3607cd01fb507ed01eaa077dc1df6004078bc1b6d))) (cond (Nat.blt j 41) (cond (Nat.blt j 39) 0x7a5fedac1dcfe98a0400da7658041ef70c007c9c1b3d1a8073cc1cf4001fa000dca7604371d96010632c1ac1ff8067c43b69d20122b06e842838068841eb3076fc1cf00a0c01eb406c06890286b076a19e094620a1fc1fbf0a4e51e029220929c6f449c1c3407ffc006a8c1fb306cd5dcda881fe40c28bb42cfb96529041c3207ff40521cb0b07ed48424174dc52a07b73ed6c100e90ef01ff7070b004c1c12d44067f181ec00cb64404032e51010a08c1ea866d06bd0784cf8f889b8293a26f072c42801bed0a2ec28c05b807aa0283f311e50f01bc90a0d57d8283407ca81cba06dd8d8c1e762771ab0728ccf41f7907ddd18459428e200da74404bd8369086015b47f71028f40a862180418ffb9862090400f8a4c962a0437290e010002a1d94107eac1c01da72eb2ec07eb41c439002a6108101f1f446fa7c875a069f21968107e9d0e1d4a81060c4ee8b9c1b01ee20bf0128828a60a5ac3f729e0100a97420591ee23d0098747041fa206100a873704ca8b841e7407fc50c032d086010678c2e401429687680a3f41fa0075e028e16c40c1ae17631300c87428041e340a2a8283907ad4007f883bc1ffd0e007ff818c1f7d001fb3067b879c1eb40a0901b60 (cond (Nat.blt j 40) 0x100a96460429625e24b806b982e8706fe828b106ea8500a8746041ab306dec297d0a5f01bb506e9c306eb01ba206dd01b730cb9848041b7106fe42876006dc1bee0a1d41ba306dc01ffb06dc41dff06e881e20029f6d928106ac01ae306fb000a2b029653bc07f8c29676700fd9758054dc1b69194cd4c6972592810a5e8d941ae407fd002d909c1d9feb6a042973a5dc94a04dac1a640a5cc1a660699429711a9068d018fd06fa4052d54c962a041ef307fbc04bd4b9078a12e96b403b721410a1d41beb5ab07ea0d88293c07bcc29d882014ed06aecca93a41e8296b52a54c862a054a01b3fdce985a040daeb97a0429b800a87610428a70e800a86540429390a28cba01d290a1a2e61d864133a07be41be407e80b9429d842014e543a762a041ab20a76418047dc297900a764204ca47d6e61842410a4fc1c4293600864150402a191811c1a76255f01fee00dc87604293e4aca4c762a0418ba06838f06aa120fe98580522f80fdca58053e297219281001b370a5cc2a1d0a01077b4037c069b81b3600c9752041fb7573074a01fb50a4d80361d08106343c962a0613258a81062c00371d181743710c201daeb64a076ba5d281dae984a06e610c241069e01b25 0x10a6f01b2e0a6e44427621a0594240a3d029ad0a8c4282b08193c0a6fdbb57f028eb0a39800a0ac193c0a6a8196c00183d0a6079c81f223829a22c29f70a4941b23075a9cc45070e828f107db028e912487c942a05dd3fb72524106b8d0d04981d7b87dc42a041e60078f800a3b829a70a6a440a0e0367967b07da44d829e1a5c943a0598002f84a00a2f10cdb8829e101a8c1f3942f6e126f63e0a78765b90ac1075f419e767727f96cb42a0403428e80a684fe01fff0a68c86ac0fed65804035d9401001d3b0a6dc286d281ae70a394297e3f543107ff029a0068adb0c03a306ab828b60a2ec052e0c1d3942f4f7ed9620905b5b70a0b01927069fc1f30068e81a64069a41aa10698800a5c4207cbd0951b028f307cf19b028b64221775a6064981a6300282a066ac1d81d7ddcfeb9a0430a3c41f3d07cea9db252c10a2b828b346a1745a30648c1a6000b4660a5f9ad418ab469423062a599819e6072b90890f509c1a7a001c240a2ec1f360a2cd3c81f3706a9828ee46610306af820a5b01f2546742f46a0a288006bbce00e91acd98c29a50629819af0218b2c2c11bb962cb0b042b8287d46500025d88c13e800a9622041aed4b55ab0a5d001d909414b5)) (cond (Nat.blt j 42) 0x11028e887c962a0428fe0690a3ad2075ad30a3d5ac828bf5028e1073dc2969073e42a2c0a6d42a2b75c942a04297c00032590c10a3f09fedc649041d670798dab89073cc1cf50a6c5d7718a810c2a26071e429640a2f028ba0a3c21f718a817b507a841b2507a8c1dbd0029761dac01c2d070b004640a7e55ec9f06b0acc28aa7028b70a3d4ac4fdcfe028b90a9c4292f06be01faa07ada9db2cec107ea9db8e0a2dc58432d90a010a9f860a3d11c8ac81981e25b2d52810a4f81b20078f02a2106db858da9c2a20070a65972d2c10ed753804875dc42a0480729801f722cb96fb4b06e5bd52c10a4e01afaf5421090429fa6a00a7e7ee5952410a5a82a5942017af0065201041c7f0029340f20a6c829b352b068065fc1e620a2a018fc853cb2b0440a69429b85640a6cc297e06ce95b81bbb5bd0a592129d4e8106bdc24e90a39888c3a818670a9a400694f3061982a680028797247680d1881a018f0070a029e50a58c1b760a7f818390e70a5c428aa06fe803ed95414f10ea0a68000a19bfb7256410a387fb724a414eb1fd22f74c921a0418eb00952130429d0420107084297a0a6f8384293c0a28dd72592817fb07c8400a3f41a6e0a6c429b20a6cc28b2 (cond (Nat.blt j 43) 0x41b7600d876104006fa42a350a1fc2aa50a6f82a3c0a4801c7200ca852042a2907ae01bf00a9e030a38820a7f01c7c5b6070882924070916e000a3c81c2600292575c962a05d3258a810a4e829f15ab0a7e01c78f652109041978b97f65b040402ae10a9d9ef41ca007bb020a8b419a20a4d8296c0aac828eb0a5c029b606dec1d300a3fc28fe0a480293701cd40194c9c10096535041b780a3e828f900b65450461250a3f040aab82a260a4c82aa4a5dc43a043fca0a984293885c964a04293b0a4f42a2e6a6001cb20a5a429300a5842966070cc3f4283a0a3c6e5fd92c10a3c82aa60a5e81cae0a8f40079e828b200c976104283607ed428e10a4f820a5982963070c03e828370a3b81ebd0a3c028b30a5e01cac0a8ec00aa9c29ffa8dc75a06976d92810a8542804fc02a280a8e02a2667e001db856400964270490a5842aa20a7e829260a7f02a1d4a010a7f029fe677181e720a2a8282f07eb857366b3a5dc93a042a3593cb62a041df17306eb0a4ce4f2d0a81002a300a7fc2a2f07ec41fb7073f429310769dcb9ab004a20a8c02a2e07ec01fb9073f0292b0a4b41da667685c962a0429fd001ca10a4e01fb307afc2930070c41fb40a4d0cb828b3 0x40000000f04000007c1000002f0400000fc1000005f0400001bc1000008f04000027c100000af04000033c100000df040261d8c1009876504021d9401000007f0661f2dac100eb9650661fadac100b97610402e6184100cb98604032dd94100eb7650432e1d601073d400c841413332f70a5ec29a00a1b8bd81eff074d9f805ac5a5ce8036a5d011280e30770a96208052e03c89d4018c808100a63250437298a011e53690a932180515a25a30a8c420a6842ae24b10a2e02966077a82a2d0aab43b03f828fb001b65073a0297f0e60a5dc297c071e01ba20a5ec28fa2030a8d81ce563c0a8d02a2c070f01bb9070f820a3a83dc3f18a0007fb43001ce4065e029af0a4a029270e90a49400a8cc1ce20eda538042ab90a8a028e806ed41cb50a9fc1bb6622624067d588c1cae5e3067c803619501))))))

theorem ok : empty (outer blk 44 700 45 0 start).last = true := by decide +kernel

end CC8
theorem oma_aux_81e44aeafd : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 44 700 45 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1724 : CC8.value h 1724 = h 6 11 12 := CC8.value_turn h 6 11 12
    have v1726 : CC8.value h 1726 = h 6 11 14 := CC8.value_turn h 6 11 14
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2476 : CC8.value h 2476 = h 9 10 12 := CC8.value_turn h 9 10 12
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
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
        exists_eq_left, v1724]
      cases h 6 11 12 <;> cases h 5 7 8 <;> decide
    · revert x9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 6 11 12 <;> cases h 5 7 8 <;> decide
    · revert x10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v2476]
      cases h 0 1 2 <;> cases h 9 10 12 <;> decide
    · revert x11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert x12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1726]
      cases h 6 11 14 <;> decide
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

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2]
  intros
  have aux2 := oma_aux_81e44aeafd
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3] at aux2
  apply aux2
  all_goals assumption
